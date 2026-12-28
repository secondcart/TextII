#!/usr/bin/env python3
"""After lake build, run GameServer's actual hint matcher at every model step."""
from pathlib import Path
import json
import re
import subprocess
import tempfile

from hint_paths import parse_steps

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / '.lake/gamedata'
HEADER = '''
import Game
import GameServer.CheckProof.FindHints

set_option linter.all false
set_option maxHeartbeats 3000000

open Lean Meta Elab Tactic GameServer in
elab "checkTextIIHint" world:str idx:num step:num extra:num expected:str : tactic => withMainContext do
  let some lv ← getLevel? ⟨`MyGame, world.getString.toName, idx.getNat⟩
    | throwError "level not found"
  let goal ← getMainGoal
  let hs ← findHints goal lv
  let prompt := hs.filter (!·.hidden)
  let code := (hs.filter (·.hidden)).map (·.text)
  let need := "入力例　`" ++ expected.getString ++ "`"
  unless prompt.size == 1 && prompt.all (fun h => !h.text.trimAscii.isEmpty) && code == #[need] do
    throwError "Hint mismatch at {world.getString} {idx.getNat}, step {step.getNat}: expected one visible hint and {need}, got {repr (hs.map (·.text))}"

  -- Probe the same goal with an unrelated local fact, without changing the proof.
  if extra.getNat == 1 then
    let fact ← mkEq (mkNatLit 37) (mkNatLit 37)
    withLocalDeclD `extraStep fact fun _ => do
      let probe ← mkFreshExprMVar (← goal.getType)
      let more ← findHints probe.mvarId! lv
      unless more.map (·.text) == hs.map (·.text) do
        throwError "Different hints with an extra fact at {world.getString} {idx.getNat}, step {step.getNat}: {repr (more.map (·.text))}"

open Set
open scoped Topology BigOperators
universe cantorU
'''


def check_exported_text(path, source, data):
    """Check the text the server will show, including Lean string escapes."""
    for field in ('title', 'introduction', 'conclusion'):
        match = re.search(r'^' + field.capitalize() + r' "((?:[^"\\]|\\.)*)"', source, re.M)
        assert match, (path, field)
        expected = match[1].strip().replace('\\\\', '\\').replace(r'\"', '"')
        assert data[field].strip() == expected, (path, field, 'exported text')


def check_inventory():
    entries = 0
    pattern = re.compile(r'/--((?:(?!-/)[\s\S])*?)-/\s*(Definition|Theorem)Doc\s+(\S+)')
    for folder in ('Doc', 'Topics'):
        for source in (ROOT / 'Game' / folder).rglob('*.lean'):
            for description, kind, raw in pattern.findall(source.read_text(encoding='utf-8')):
                name = raw.strip('«»')
                path = DATA / f'doc__{kind.lower()}__{name}.json'
                entry = json.loads(path.read_text(encoding='utf-8'))
                assert entry['name'] == name and description.strip() in entry['content'], (source, name)
                entries += 1
    return entries


def check_unlocks(path, src, data, available):
    """Check inherited and newly unlocked items independently of local bans."""
    for kind, names in available.items():
        items = data[kind.lower() + 's']
        declared = {key.strip('«»') for line in re.findall(r'^New' + kind + r' (.+)$', src, re.M)
                    for key in line.split()}
        # Maps 15 also registers the hidden short name accepted in (…).symm.
        if kind == 'Theorem' and path.stem == 'L15_AbsSqrt':
            declared.add('symm')
        new = {item['name'] for item in items if item['new']}
        assert new == declared, (path, kind, 'new items', new ^ declared)
        names.update(declared)
        actual = {item['name'] for item in items if not item['locked']}
        assert actual == names, (path, kind, 'unlocks along prerequisites', actual ^ names)


def main():
    game = json.loads((DATA / 'game.json').read_text(encoding='utf-8'))
    root_text = (ROOT / 'Game.lean').read_text(encoding='utf-8')
    edges = set(re.findall(r'^Dependency (\w+) → (\w+)$', root_text, re.M))
    assert set(map(tuple, game['worlds']['edges'])) == edges, 'Unexpected automatic world dependency'
    assert game['tile']['languages'] == ['ja'], 'Language mismatch'
    caption = re.search(r'^CaptionLong "(.+)"$', root_text, re.M)[1]
    assert game['tile']['long'] == caption, 'CaptionLong'
    entries_checked = check_inventory()
    # Cross-check the new glossary against the entries GameServer actually exports.
    glossary = (ROOT / 'Game/Doc/CoreObjects.lean').read_text(encoding='utf-8')
    entries = re.findall(r'^(Definition|Theorem)Doc (\S+)', glossary, re.M)
    assert entries
    for kind, item in entries:
        name = item.strip('«»')
        path = DATA / f'doc__{kind.lower()}__{name}.json'
        doc = json.loads(path.read_text(encoding='utf-8'))
        assert doc['name'] == name and doc['content'].strip() and doc['introducedIn'], path
    # These results are reused in later levels, including the quantifier world.
    for lemma, world, number in [
        ('impAsOr', 'Implications', 4), ('negImp', 'Quantifiers', 25),
        ('contraIff', 'Implications', 11), ('evenOfFour', 'Implications', 11),
        ('evenOfSquare', 'Implications', 16),
        ('notBForall', 'Quantifiers', 16), ('notBExists', 'Quantifiers', 16),
        ('notAll', 'Quantifiers', 21), ('notExists', 'Quantifiers', 22),
    ]:
        name = 'TextII.' + lemma
        path = DATA / f'doc__theorem__{name}.json'
        doc = json.loads(path.read_text(encoding='utf-8'))
        assert doc['name'] == name and f'`{name} ' in doc['content'], path
        assert {'world': world, 'level': number} in doc['introducedIn'], path
    for kind, name, number in [
        ('definition', 'Set.univ', 19), ('definition', 'TextII.PosNat', 22),
        ('theorem', 'Set.forall_mem_univ', 19), ('theorem', 'Set.exists_mem_univ', 19),
    ]:
        path = DATA / f'doc__{kind}__{name}.json'
        doc = json.loads(path.read_text(encoding='utf-8'))
        assert doc['name'] == name and doc['content'].strip(), path
        assert {'world': 'Quantifiers', 'level': number} in doc['introducedIn'], path
        if name == 'TextII.PosNat':
            assert '↑n' in doc['content'] and 'n.val' in doc['content'], path
    for key, number in [('implicationBool', 2), ('implicationTable', 18)]:
        name = 'TextII.' + key
        path = DATA / f'doc__definition__{name}.json'
        doc = json.loads(path.read_text(encoding='utf-8'))
        assert doc['name'] == name and f'`{name} p q`' in doc['content'], path
        assert {'world': 'Inference', 'level': number} in doc['introducedIn'], path
    # Check that every revised glossary entry is exported with its full description
    # and the same first level where it was previously introduced.
    set_items = [
        ('tactic', 'ext', 5), ('tactic', 'subst', 8),
        ('theorem', 'Set.mem_insert_iff', 5), ('theorem', 'Set.mem_singleton_iff', 5),
        ('theorem', 'or_assoc', 6), ('theorem', 'or_self', 6),
        ('theorem', 'Set.Subset.antisymm', 11), ('theorem', 'le_of_not_gt', 12),
        ('theorem', 'mul_pos', 12), ('theorem', 'sub_pos', 12),
        ('theorem', 'False.elim', 13), ('theorem', 'Set.empty_subset', 14),
        ('theorem', 'Set.ext', 5), ('theorem', 'TextII.eqIffSubsetBoth', 11),
        ('theorem', 'TextII.emptySubset', 14),
        ('definition', 'Set.Ioo', 12), ('definition', 'TextII.squareBelowFour', 3),
        ('definition', 'TextII.Obj', 16), ('definition', 'TextII.mixedC', 16),
        ('definition', 'TextII.mixedA', 20),
    ]
    for kind, name, number in set_items:
        path = DATA / f'doc__{kind}__{name}.json'
        doc = json.loads(path.read_text(encoding='utf-8'))
        assert doc['name'] == name and doc['introducedIn'] == [{'world': 'Sets', 'level': number}], path
        assert '`' in doc['content'] and len(doc['content']) > 50, path
        if name == 'TextII.Obj':
            note = '`(TextII.Obj.num 1).single.single` は `TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1))` と同じ符号'
            assert note in doc['content'], path
            level = json.loads((DATA / 'level__Sets__16.json').read_text(encoding='utf-8'))
            assert note in level['introduction'], 'Missing Obj notation in exported introduction'
    # Compare the new set-operation and shared theorem documentation to
    # GameServer's exported inventory, not just the Lean source.
    operation_items = []
    for source in ('Game/Doc/Support.lean', 'Game/Topics/SetOperations.lean'):
        content = (ROOT / source).read_text(encoding='utf-8')
        for description, kind, item in re.findall(
            r'/--((?:(?!-/)[\s\S])*?)-/\n(Definition|Theorem)Doc (\S+) as ', content
        ):
            name = item.strip('«»')
            path = DATA / f'doc__{kind.lower()}__{name}.json'
            doc = json.loads(path.read_text(encoding='utf-8'))
            signature = re.search(r'`[^`]+`', description)[0]
            assert doc['name'] == name and doc['introducedIn'], path
            assert signature in doc['content'] and len(doc['content']) > len(signature), path
            operation_items.append(name)
    assert len(operation_items) == 50
    family_items = []
    topic = (ROOT / 'Game/Topics/SetFamilies.lean').read_text(encoding='utf-8')
    for description, kind, name in re.findall(
        r'/--((?:(?!-/)[\s\S])*?)-/\n(Definition|Theorem)Doc (\S+) as ', topic
    ):
        path = DATA / f'doc__{kind.lower()}__{name}.json'
        doc = json.loads(path.read_text(encoding='utf-8'))
        signature = re.search(r'`[^`]+`', description)[0]
        assert doc['name'] == name and doc['introducedIn'], path
        assert signature in doc['content'] and len(doc['content']) > len(signature), path
        if name == 'TextII.PositiveIndex':
            assert '↑↑n' in doc['content'] and '(n.val : ℝ)' in doc['content'], path
        family_items.append(name)
    assert len(family_items) == 33
    power_items = []
    topic = (ROOT / 'Game/Topics/PowersetsProducts.lean').read_text(encoding='utf-8')
    for description, kind, name in re.findall(
        r'/--((?:(?!-/)[\s\S])*?)-/\n(Definition|Theorem)Doc (\S+) as ', topic
    ):
        path = DATA / f'doc__{kind.lower()}__{name}.json'
        doc = json.loads(path.read_text(encoding='utf-8'))
        signature = re.search(r'`[^`]+`', description)[0]
        assert doc['name'] == name and doc['introducedIn'], path
        assert signature in doc['content'] and len(doc['content']) > len(signature), path
        power_items.append(name)
    assert len(power_items) == 27
    relation_items = []
    topic = (ROOT / 'Game/Topics/Relations.lean').read_text(encoding='utf-8')
    for description, kind, name in re.findall(
        r'/--((?:(?!-/)[\s\S])*?)-/\n(Definition|Theorem)Doc (\S+) as ', topic
    ):
        path = DATA / f'doc__{kind.lower()}__{name}.json'
        doc = json.loads(path.read_text(encoding='utf-8'))
        assert doc['name'] == name and doc['introducedIn'], path
        assert description.strip() in doc['content'], path
        relation_items.append(name)
    assert len(relation_items) == 26
    for world, count in [('EquivalenceRelations', 44), ('OrderRelations', 64), ('Maps', 34), ('Bijections', 43), ('ImagesPreimages', 35), ('CompositionQuotients', 36), ('FiniteInfinite', 50), ('CardinalityBijections', 70), ('CountableSets', 79), ('UncountableSets', 80), ('CantorTheorem', 32), ('NaiveSetTheory', 27), ('ZFCAxioms', 43), ('ChoiceAxiom', 59), ('NaturalConstruction', 55), ('NumberConstruction', 116), ('StructureIsomorphisms', 53), ('BasicExercises', 46), ('AdvancedExercises', 53)]:
        topic = (ROOT / 'Game/Topics' / f'{world}.lean').read_text(encoding='utf-8')
        topic_entries = re.findall(r'/--((?:(?!-/)[\s\S])*?)-/\n(Definition|Theorem)Doc (\S+) as ', topic)
        assert len(topic_entries) == count, world
        for description, kind, name in topic_entries:
            path = DATA / f'doc__{kind.lower()}__{name}.json'
            doc = json.loads(path.read_text(encoding='utf-8'))
            assert doc['name'] == name and doc['introducedIn'], path
            assert description.strip() in doc['content'], path
            if name == 'TextII.omitTwoNotSubset':
                assert doc['introducedIn'] == [{'world': world, 'level': 16}], path
    # Ne.symm moved from world 26 to the abstract successor proof in world 25.
    ne_doc = json.loads((DATA / 'doc__theorem__Ne.symm.json').read_text(encoding='utf-8'))
    assert ne_doc['introducedIn'] == [{'world': 'NaturalConstruction', 'level': 35}]
    assert 'Ne.symm (h : a ≠ b) : b ≠ a' in ne_doc['content']
    for world, number, locked in [('NaturalConstruction', 34, True), ('NaturalConstruction', 35, False),
                                  ('NumberConstruction', 63, False)]:
        path = DATA / f'level__{world}__{number}.json'
        entries_ne = [t for t in json.loads(path.read_text(encoding='utf-8'))['theorems'] if t['name'] == 'Ne.symm']
        assert len(entries_ne) == 1 and entries_ne[0]['locked'] == locked and not entries_ne[0]['disabled'], path
    # Verify the published text and the actual unlock points of the new map tools.
    tactic = json.loads((DATA / 'doc__tactic__funext.json').read_text(encoding='utf-8'))
    assert all(x in tactic['content'] for x in ('`funext x`', '`f x = g x`', '`ext x`', '`x ∈ S ↔ x ∈ T`'))
    for name, number in [('TextII.graphUnique', 5), ('Eq.symm', 15), ('congrFun', 16)]:
        path = DATA / f'doc__theorem__{name}.json'
        doc = json.loads(path.read_text(encoding='utf-8'))
        assert doc['introducedIn'] == [{'world': 'Maps', 'level': number}], path
        assert f'`{name} ' in doc['content'], path
    for number in range(1, 30):
        path = DATA / f'level__PowersetsProducts__{number}.json'
        items = json.loads(path.read_text(encoding='utf-8'))['tactics']
        decide = [item for item in items if item['name'] == 'decide']
        assert len(decide) == 1 and not decide[0]['locked'], path
        assert decide[0]['disabled'] == (number in (21, 24)), path
    insert_doc = json.loads((DATA / 'doc__definition__Insert.insert.json').read_text(encoding='utf-8'))
    assert 'x ∈ insert a A ↔ x = a ∨ x ∈ A' in insert_doc['content']

    for kind, name, number in [
        ('theorem', 'Finset.insert_eq_of_mem', 7), ('definition', 'Insert.insert', 7),
        ('theorem', 'Finset.mem_powerset', 8),
        ('theorem', 'Finset.mem_singleton', 8),
        ('theorem', 'Finset.mem_insert', 9),
        ('definition', 'Prod.fst', 12), ('definition', 'Prod.snd', 12),
        ('theorem', 'Prod.ext', 12), ('theorem', 'Finset.mem_product', 24),
        ('theorem', 'Subtype.ext', 29), ('theorem', 'trans', 29),
        ('definition', 'Trans.trans', 29),
    ]:
        path = DATA / f'doc__{kind}__{name}.json'
        assert json.loads(path.read_text(encoding='utf-8'))['introducedIn'] == [
            {'world': 'PowersetsProducts', 'level': number}
        ], path

    # The items must be usable at the actual first exercises, not merely documented.
    for world, number, kind, name, locked in [
        ('PowersetsProducts', 7, 'theorems', 'Finset.insert_eq_of_mem', False),
        ('PowersetsProducts', 7, 'definitions', 'Insert.insert', False),
        ('PowersetsProducts', 8, 'theorems', 'Finset.mem_powerset', False),
        ('PowersetsProducts', 12, 'theorems', 'Prod.ext', False),
        ('PowersetsProducts', 12, 'definitions', 'Prod.fst', False),
        ('PowersetsProducts', 24, 'theorems', 'Finset.mem_product', False),
        ('PowersetsProducts', 28, 'theorems', 'Subtype.ext', True),
        ('PowersetsProducts', 28, 'theorems', 'trans', True),
        ('PowersetsProducts', 29, 'theorems', 'Subtype.ext', False),
        ('PowersetsProducts', 29, 'theorems', 'trans', False),
        ('EquivalenceRelations', 10, 'theorems', 'trans', False),
        ('Bijections', 10, 'theorems', 'trans', False),
        ('Bijections', 13, 'definitions', 'Classical.choose', False),
        ('Bijections', 13, 'theorems', 'Classical.choose_spec', False),
        ('Bijections', 14, 'definitions', 'TextII.inverseOfSurj', False),
        ('Bijections', 15, 'theorems', 'TextII.inverseRight', False),
        ('Bijections', 18, 'theorems', 'congrFun', False),
        ('Bijections', 32, 'theorems', 'TextII.bijectiveIffInverse', False),
        ('ImagesPreimages', 3, 'definitions', 'Set.preimage', False),
        ('ImagesPreimages', 8, 'theorems', 'TextII.sqLeLower', False),
        ('ImagesPreimages', 11, 'theorems', 'TextII.imageSubsetIff', False),
        ('ImagesPreimages', 12, 'theorems', 'TextII.squareImageSubset', False),
        ('ImagesPreimages', 13, 'theorems', 'TextII.squarePreimageRay', False),
        ('ImagesPreimages', 15, 'theorems', 'TextII.sqLeTwo', True),
        ('ImagesPreimages', 15, 'theorems', 'TextII.oneLeSq', True),
        ('ImagesPreimages', 16, 'theorems', 'TextII.sqLeTwo', False),
        ('ImagesPreimages', 16, 'theorems', 'TextII.oneLeSq', False),
        ('CompositionQuotients', 7, 'theorems', 'TextII.compBijectiveParts', True),
        ('CompositionQuotients', 8, 'theorems', 'TextII.compBijectiveParts', False),
        ('CompositionQuotients', 13, 'definitions', 'Quotient.lift', False),
        ('CompositionQuotients', 13, 'theorems', 'TextII.descendOnRep', True),
        ('CompositionQuotients', 14, 'theorems', 'TextII.descendOnRep', False),
        ('CompositionQuotients', 16, 'theorems', 'congrFun', False),
        ('CompositionQuotients', 27, 'theorems', 'TextII.projectionInjectiveIff', True),
        ('CompositionQuotients', 28, 'theorems', 'TextII.projectionInjectiveIff', False),
        ('CompositionQuotients', 32, 'definitions', 'Subtype.val', False),
        ('OrderRelations', 3, 'theorems', 'Subtype.ext', False),
        ('Maps', 15, 'theorems', 'Eq.symm', False),
        ('Maps', 15, 'theorems', 'symm', False),
        ('FiniteInfinite', 24, 'theorems', 'symm', False),
        ('FiniteInfinite', 33, 'definitions', 'TextII.posOne', True),
        ('FiniteInfinite', 34, 'definitions', 'TextII.posOne', False),
        ('FiniteInfinite', 33, 'theorems', 'TextII.existsNonEven', True),
        ('FiniteInfinite', 34, 'theorems', 'TextII.existsNonEven', False),
        ('FiniteInfinite', 35, 'theorems', 'TextII.dedekindInfinite', True),
        ('FiniteInfinite', 36, 'theorems', 'TextII.dedekindInfinite', False),
        ('FiniteInfinite', 35, 'definitions', 'Equiv.ofBijective', True),
        ('FiniteInfinite', 36, 'definitions', 'Equiv.ofBijective', False),
        ('FiniteInfinite', 45, 'theorems', 'TextII.succNotSurjective', True),
        ('CardinalityBijections', 1, 'theorems', 'TextII.succNotSurjective', False),
        ('CardinalityBijections', 14, 'definitions', 'TextII.sbMap', True),
        ('CardinalityBijections', 15, 'definitions', 'TextII.sbMap', False),
        ('CardinalityBijections', 26, 'theorems', 'TextII.schroederBernstein', True),
        ('CardinalityBijections', 27, 'theorems', 'TextII.schroederBernstein', False),
        ('CardinalityBijections', 41, 'definitions', 'Fin.val', True),
        ('CardinalityBijections', 42, 'definitions', 'Fin.val', False),
        ('StructureIsomorphisms', 34, 'theorems', 'TextII.posNatSameSizeInt', True),
        ('StructureIsomorphisms', 35, 'theorems', 'TextII.posNatSameSizeInt', False),
        ('CountableSets', 25, 'theorems', 'Nat.add_zero', True),
        ('CountableSets', 26, 'theorems', 'Nat.add_zero', False),
        ('NaturalConstruction', 41, 'theorems', 'Nat.add_zero', True),
        ('NaturalConstruction', 42, 'theorems', 'Nat.add_zero', False),
        ('CardinalityBijections', 27, 'theorems', 'Nat.add_zero', True),
        ('CountableSets', 12, 'definitions', 'Nat.cast', True),
        ('CountableSets', 13, 'definitions', 'Nat.cast', False),
        ('CountableSets', 51, 'theorems', 'TextII.block3CountablyInfinite', True),
        ('CountableSets', 52, 'theorems', 'TextII.block3CountablyInfinite', False),
        ('CountableSets', 54, 'theorems', 'TextII.rationalsByDenominator', True),
        ('CountableSets', 55, 'theorems', 'TextII.rationalsByDenominator', False),
        ('CountableSets', 55, 'theorems', 'TextII.commonEnumerationSurj', True),
        ('CountableSets', 56, 'theorems', 'TextII.commonEnumerationSurj', False),
        ('CountableSets', 39, 'theorems', 'one_mul', True),
        ('NumberConstruction', 64, 'theorems', 'one_mul', True),
        ('NumberConstruction', 65, 'theorems', 'one_mul', False),
        ('StructureIsomorphisms', 27, 'theorems', 'one_mul', True),
        ('StructureIsomorphisms', 28, 'theorems', 'one_mul', False),
        ('Maps', 16, 'theorems', 'congrFun', False),
        ('Maps', 24, 'theorems', 'TextII.graphUnique', False),
        ('Maps', 31, 'theorems', 'Subtype.ext', False),
        ('UncountableSets', 6, 'theorems', 'congrFun', False),
        ('UncountableSets', 20, 'theorems', 'congrFun', False),
        ('UncountableSets', 35, 'definitions', 'Nat.cast', False),
        # A theorem for the exact target becomes available on the following level.
        *(('UncountableSets', n + step, 'theorems', 'TextII.' + key, step == 0)
          for n, key in [(5, 'diagonalEntryNe'), (33, 'intervalNotCountable'),
                         (35, 'natRealStrict'), (38, 'irrationalRealsNotCountable'),
                         (40, 'bitsRoundTrip'), (41, 'setRoundTrip'), (43, 'diagonalSet')]
          for step in (0, 1)),
        *(('CantorTheorem', n + step, 'theorems', 'TextII.' + key, step == 0)
          for n, key in [(7, 'cantorMissingRange'), (15, 'cantorEmptyPowerUnique'), (17, 'cantorThreeDiagonal'),
                         (21, 'cantorNoGreatestSize'), (26, 'cantorBoolNoEquivByCard'), (27, 'cantorBoolDiagonal'),
                         (28, 'cantorBoolDiagonalNeBoth'), (29, 'cantorDecodeOutside')]
          for step in (0, 1)),
    ]:
        path = DATA / f'level__{world}__{number}.json'
        items = json.loads(path.read_text(encoding='utf-8'))[kind]
        matching = [item for item in items if item['name'] == name]
        assert len(matching) == 1 and matching[0]['locked'] == locked, (path, name, matching)
        if name in ('symm', 'Eq.symm'):
            assert matching[0]['hidden'] == (name == 'symm'), (path, name, 'symmetry display')
    for name, number in [('relativeDeMorganUnion', 13), ('relativeDeMorganInter', 14),
                         ('interDistribUnion', 16), ('unionDistribInter', 17), ('symDiffEmptyIff', 19)]:
        path = DATA / f'doc__theorem__TextII.{name}.json'
        assert json.loads(path.read_text(encoding='utf-8'))['introducedIn'] == [
            {'world': 'SetOperations', 'level': number}
        ], path
    for world, number, tokens in [
        ('SetOperations', 12, (r'`U \ A ∩ (U \ B)`', '同じ優先順位で左から結合')),
        ('SetOperations', 20, (r'`U \ A ∪ U \ B ∩ (U \ C)`',)),
        ('SetFamilies', 15, ('↑↑n', '(n.val : ℝ)', '第4回')),
        ('SetFamilies', 16, ('↑↑n', '(n.val : ℝ)')),
        ('SetFamilies', 23, (r'`fun i => U \ A i`', '束縛変数', r'`(fun i => U \ A i) i`')),
        ('PowersetsProducts', 1, ('`𝒫 A`',)),
        ('PowersetsProducts', 20, ('`A ×ˢ B`',)),
        ('EquivalenceRelations', 24, ('⟦1⟧ = ⟦4⟧', '1 ≈ 4', 'TextII.modRel 3 1 4')),
        ('EquivalenceRelations', 25, ('⟦1⟧ = ⟦2⟧', '1 ≈ 2', 'Quotient.exact')),
        ('OrderRelations', 25, ('`Set ℕ` 全体', 'Or.inl rfl', 'Or.inr rfl')),
        ('OrderRelations', 38, ('12 ∣ ↑u', '12 ∣ u.val')),
    ]:
        path = DATA / f'level__{world}__{number}.json'
        assert all(token in json.loads(path.read_text(encoding='utf-8'))['introduction'] for token in tokens), path
    renamed = 0
    order_renamed = 0
    chunks = [HEADER]
    # Keep a useful intermediate result in context for the entire proof.
    saved = {
        ('CardinalityBijections', 26): 'TextII.sbInjective f g hf',
        ('UncountableSets', 31): 'TextII.ternaryInj',
        ('CantorTheorem', 13): 'TextII.cantorSizeLE α',
    }
    # For Worlds 22 and 23, compare the generated inventory with each definition
    # and theorem as the learner encounters it, including local restrictions.
    introduced22 = {}
    renames22 = {
        2: ('hx', 'member'), 9: ('p', 'pair'), 11: ('h', 'selfIff'),
        12: ('h', 'witness'), 14: ('h', 'unrestricted'), 15: ('V', 'everyone'),
        17: ('hx', 'member'), 18: ('hRR', 'self'), 20: ('hRA', 'inA'),
        24: ('x', 'obj'), 26: ('h', 'universal'), 27: ('hi', 'selfIff'),
    }
    introduced23 = {}
    renames23 = {
        3: ('x', 'obj'), 4: ('hC', 'members'), 5: ('h1', 'firstEq'),
        6: ('hDA', 'first'), 7: ('hxB', 'inB'), 8: ('hS', 'members'),
        9: ('hx', 'member'), 10: ('P', 'power'), 12: ('B', 'part'),
        13: ('hR', 'condition'), 16: ('hn', 'neq'), 17: ('hy', 'equal'),
        18: ('x', 'obj'), 19: ('hB', 'image'), 22: ('he', 'isEmpty'),
        23: ('hs', 'successor'), 24: ('I', 'domain'), 25: ('b', 'other'),
        27: ('hzx', 'eqx'), 28: ('hzy', 'eqy'), 29: ('hxy', 'cycle'),
        30: ('hyx', 'inner'), 31: ('n', 'index'), 32: ('hp', 'prev'),
    }
    introduced24 = {}
    choice_keys = set(re.findall(r'^(?:Definition|Theorem)Doc (\S+) as ',
                                 (ROOT / 'Game/Topics/ChoiceAxiom.lean').read_text(encoding='utf-8'), re.M))
    renames24 = {
        2: ('i', 'index'), 3: ('hc', 'valid'), 4: ('i', 'noIndex'), 5: ('i', 'index'),
        9: ('i', 'impossible'), 10: ('j', 'rest'), 11: ('hx', 'first'), 13: ('hS', 'inhabited'),
        17: ('hn', 'leftMem'), 18: ('hmin', 'least'), 20: ('hhalf', 'halfIn'),
        21: ('hbound', 'bounds'), 22: ('hhalf', 'inInterval'), 23: ('hx', 'element'), 25: ('hMX', 'reverse'),
        26: ('hfin', 'finite'), 27: ('hne', 'inhabited'), 30: ('i', 'index'), 31: ('hab', 'forward'),
        33: ('hb0', 'eqZero'), 34: ('J', 'member'), 35: ('hIJ', 'inclusion'), 36: ('haJ', 'member'),
        37: ('h1J', 'oneIn'), 38: ('hb', 'second'), 39: ('ha', 'member'), 40: ('h2', 'first'),
        41: ('hne', 'inhabited')
    }
    introduced25 = {}
    natural_keys = set(re.findall(r'^(?:Definition|Theorem)Doc (\S+) as ',
                                  (ROOT / 'Game/Topics/NaturalConstruction.lean').read_text(encoding='utf-8'), re.M))
    renames25 = {
        3: ('hn', 'emptyAt'), 7: ('hx', 'oneMem'), 8: ('h1', 'oneIn'),
        9: ('h', 'candidate'), 10: ('h2', 'inTriple'), 11: ('hx', 'member'),
        12: ('hJI', 'inside'), 14: ('hxJ', 'inCandidate'), 15: ('hx', 'inOmega'),
        16: ('hx', 'member'), 17: ('hx', 'inBoth'), 18: ('hx', 'inBoth'),
        19: ('hSub', 'inside'), 22: ('hn', 'member'), 23: ('hn', 'satisfies'),
        24: ('heq', 'allOfOmega'), 25: ('hx', 'inZero'), 26: ('heq', 'newElement'),
        28: ('ha', 'inA'), 29: ('heq', 'fromZero'), 30: ('hxO', 'inOmega'),
        31: ('hx', 'below'), 32: ('x', 'index'), 33: ('hx', 'selfMem'),
        34: ('hx', 'member'), 35: ('hn', 'distinct'), 36: ('x', 'leftObj'),
        38: ('hc', 'noCycle')
    }
    introduced29 = {}
    advanced_keys = set(re.findall(r'^(?:Definition|Theorem)Doc (\S+) as ',
                                   (ROOT / 'Game/Topics/AdvancedExercises.lean').read_text(encoding='utf-8'), re.M))
    renames29 = {
        4: ('h01', 'crossPoint'), 5: ('C', 'subset'), 7: ('hab', 'sameValue'), 8: ('x', 'firstClass'),
        10: ('x', 'preimage'), 12: ('x', 'fibre'), 14: ('a', 'firstRep'), 18: ('S', 'finiteSet'),
        22: ('he', 'setEq'), 24: ('h', 'pairEq'), 27: ('hn', 'atIndex'), 30: ('n', 'separator'),
        31: ('h', 'bitsEq'), 32: ('hm', 'remainder'), 33: ('hd', 'quotient'), 34: ('p', 'leftPair'),
        35: ('h', 'samePair'), 36: ('h', 'sameReal'), 37: ('hg', 'bijective'),
    }
    introduced28 = {}
    basic_keys = set(re.findall(r'^(?:Definition|Theorem)Doc (\S+) as ',
                                (ROOT / 'Game/Topics/BasicExercises.lean').read_text(encoding='utf-8'), re.M))
    renames28 = {
        1: ('ha', 'inLeft'), 2: ('x', 'point'), 3: ('ε', 'upper'), 4: ('he', 'witness'),
        5: ('hst', 'sameInput'), 6: ('hy', 'inBoth'), 7: ('hf', 'inj'), 8: ('hx', 'inPreimage'),
        9: ('hxy', 'outputEq'), 10: ('hy', 'inAll'), 11: ('hf', 'surj'), 12: ('ha', 'inClass'),
        16: ('hv', 'sameNumber'), 17: ('hp', 'positive'), 18: ('hp', 'positive'),
        19: ('h', 'evenTest'), 26: ('h', 'codeEq'), 27: ('ht', 'tailEq'), 31: ('e', 'equiv'),
        32: ('hself', 'selfIff'), 37: ('m', 'leftInput'), 39: ('he', 'orderedImages'),
    }
    introduced27 = {}
    structure_keys = set(re.findall(r'^(?:Definition|Theorem)Doc (\S+) as ',
                                    (ROOT / 'Game/Topics/StructureIsomorphisms.lean').read_text(encoding='utf-8'), re.M))
    renames27 = {
        5: ('h0', 'sumTest'), 6: ('x', 'leftArg'), 9: ('hyz', 'comparison'),
        11: ('hbad', 'contradictionEq'), 12: ('hyz', 'lastStep'), 13: ('hxy', 'sameValue'),
        14: ('hft', 'chainStep'), 15: ('hyx', 'reverseLt'), 16: ('huv', 'ordered'),
        18: ('hm', 'firstEven'), 19: ('hv', 'equalValues'), 20: ('hn', 'factorEq'),
        22: ('m', 'firstInt'), 23: ('v', 'secondValue'), 26: ('he', 'prodTest'),
        27: ('h', 'evenOne'), 28: ('hn', 'preimageEq'), 29: ('hone', 'unitEq'),
        30: ('hm', 'preservesMul'), 32: ('hfx', 'imageLe'), 34: ('hf', 'bijection'),
        37: ('e', 'iso'), 38: ('f', 'secondIso'),
    }
    introduced26 = {}
    number_keys = set(re.findall(r'^(?:Definition|Theorem)Doc (\S+) as ',
                                 (ROOT / 'Game/Topics/NumberConstruction.lean').read_text(encoding='utf-8'), re.M))
    renames26 = {
        25: ('he', 'impossible'), 34: ('hε', 'tolerance'), 35: ('hε', 'tolerance'),
        36: ('hN', 'estimate'), 38: ('h₁', 'firstBound'),
        40: ('hd', 'denPos'), 41: ('ht', 'triangle'), 42: ('hN', 'estimate'),
        44: ('hp', 'distancePos'), 47: ('hx', 'below'), 48: ('hx', 'below'),
        51: ('hr', 'endpoint'), 54: ('hx0', 'positive'), 55: ('hd', 'denom'),
        56: ('hd', 'denom'), 59: ('hq', 'inside'), 61: ('hn', 'opposite'),
        62: ('hp', 'stepPos'), 63: ('hs', 'least'), 64: ('hr', 'related'),
        65: ('hr', 'related'), 66: ('hne', 'different')
    }
    levels = steps = flexible = detours = with_saved = 0
    unlocked = {}
    for world in re.findall(r'^import Game\.Levels\.(\w+)$', root_text, re.M):
        parents = {a for a, b in edges if b == world}
        unlocked[world] = {
            kind: set().union(*(unlocked[parent][kind] for parent in parents))
            for kind in ('Definition', 'Theorem', 'Tactic')
        }
        files = sorted((ROOT / 'Game/Levels' / world).glob('L*.lean'))
        overview = ROOT / 'Game/Levels' / (world + '.lean')
        check_exported_text(overview, overview.read_text(encoding='utf-8'), game['worlds']['nodes'][world])
        assert len(files) == game['worldSize'][world]
        for index, file in enumerate(files, 1):
            src = file.read_text(encoding='utf-8')
            data = json.loads((DATA / f'level__{world}__{index}.json').read_text(encoding='utf-8'))
            assert data['module'] == f'Game.Levels.{world}.{file.stem}', file
            check_exported_text(file, src, data)
            check_unlocks(file, src, data, unlocked[world])
            restrictions = {}
            for kind in ('Theorem', 'Tactic'):
                restrictions[kind] = {k.strip('«»') for line in re.findall(r'^Disabled' + kind + r' (.+)$', src, re.M)
                            for k in line.split()}
                actual = {t['name'] for t in data[kind.lower() + 's'] if t['disabled']}
                assert actual == restrictions[kind], (file, kind, 'disabled entries', actual, restrictions[kind])
            disabled = restrictions['Theorem']
            if world == 'CantorTheorem' and index == 33:
                # This last result has no following level on which to unlock it.
                last = [t for t in data['theorems'] if t['name'] == 'TextII.cantorNoReverseEmbedding']
                assert len(last) == 1 and last[0]['disabled'], (file, 'using the goal itself')
            if world in ('NaiveSetTheory', 'ZFCAxioms', 'ChoiceAxiom', 'NaturalConstruction', 'NumberConstruction', 'StructureIsomorphisms', 'BasicExercises', 'AdvancedExercises'):
                current = {'NaiveSetTheory': introduced22, 'ZFCAxioms': introduced23,
                           'ChoiceAxiom': introduced24, 'NaturalConstruction': introduced25,
                           'NumberConstruction': introduced26, 'StructureIsomorphisms': introduced27,
                           'BasicExercises': introduced28, 'AdvancedExercises': introduced29}[world]
                for kind, fields in [('Definition', 'definitions'), ('Theorem', 'theorems')]:
                    for new in re.findall(r'^New' + kind + r' (.+)$', src, re.M):
                        for key in new.split():
                            if world == 'AdvancedExercises' and key not in advanced_keys:
                                continue
                            if world == 'BasicExercises' and key not in basic_keys:
                                continue
                            if world == 'StructureIsomorphisms' and key not in structure_keys:
                                continue
                            if world == 'NumberConstruction' and key not in number_keys:
                                continue
                            if world == 'NaturalConstruction' and key not in natural_keys:
                                continue
                            if world == 'ChoiceAxiom' and key not in choice_keys:
                                continue
                            assert key not in current, (file, 'duplicate unlock', key)
                            current[key] = (fields, index)
                            path = DATA / f'doc__{kind.lower()}__{key}.json'
                            assert json.loads(path.read_text(encoding='utf-8'))['introducedIn'] == [
                                {'world': world, 'level': index}], path
                items = {kind: {v['name']: v for v in data[kind]} for kind in ('theorems', 'definitions')}
                for key, (kind, first) in current.items():
                    item = items[kind][key]
                    assert not item['locked'] and not item['hidden'], (file, key)
                    # In worlds 26–29 the last theorem is introduced on its proof level.
                    if world in ('NumberConstruction', 'StructureIsomorphisms', 'BasicExercises', 'AdvancedExercises'):
                        own = ((key == 'TextII.ratToMyRealInj' and index == 66)
                               or (key == 'TextII.planeLineSameSize' and index == 37)
                               or (key in ('TextII.intEvenAddIso', 'TextII.negNotMonotone') and index == 39))
                        assert bool(item['disabled']) == own, (file, 'local restriction', key)
                    elif kind == 'theorems' and first == index and key.startswith('TextII.'):
                        assert item['disabled'], (file, 'using the goal itself', key)
                if world == 'NumberConstruction':
                    banned = {34: {'TextII.constCauchy'}, 66: {'TextII.ratToMyRealInj'}}
                    assert disabled == banned.get(index, set()), file
                    for key, start in [('TextII.constRawSeq', 34), ('TextII.constSeq', 35), ('TextII.CauchySeq', 35)]:
                        assert bool(items['definitions'][key]['locked']) == (index < start), (file, key)
                if world == 'AdvancedExercises':
                    # Restrict only the old conclusions. The general criteria and the new proofs stay usable.
                    helpers = {8: ['projectionSurjective'], 14: ['descendInjIff', 'reviewRangeFiber'],
                               15: ['descendSurjIff', 'toRangeSurjective'],
                               16: ['reviewQuotientRangeInj', 'reviewQuotientRangeSurj'],
                               37: ['schroederBernstein', 'lineToPlaneInj', 'planeToLineInj']}
                    for name in helpers.get(index, []):
                        item = items['theorems']['TextII.' + name]
                        assert not item['locked'] and not item['disabled'], (file, name)
                    for key in disabled:
                        assert not items['theorems'][key]['locked'], (file, key)
                if world == 'BasicExercises':
                    direct = {5: 'imageInterOfInjective', 8: 'imagePreimageSubset', 9: 'imagePreimageOfSurjective',
                              31: 'cantorNoEquiv', 32: 'noRussellObject', 39: 'negNotMonotone'}
                    assert disabled == ({'TextII.' + direct[index]} if index in direct else set()), file
                    for level, lemma in direct.items():
                        entry = items['theorems']['TextII.' + lemma]
                        assert entry['locked'] == (level == 39 and index < 39), (file, lemma)
                    required = {5: 'imageInterSubset', 9: 'reviewImagePreimageSubset', 31: 'cantorNoSurj'}
                    if index in required:
                        helper = items['theorems']['TextII.' + required[index]]
                        assert not helper['locked'] and not helper['disabled'], file
                if world == 'StructureIsomorphisms':
                    assert disabled == ({'TextII.intEvenAddIso'} if index == 39 else set()), file
                if world == 'NaturalConstruction':
                    for key, (kind, first) in current.items():
                        if kind == 'theorems' and first < index:
                            assert not items[kind][key]['disabled'], (file, 'previous theorem still disabled', key)
                    blocked = {v['name'] for v in data['tactics'] if v['disabled']}
                    assert blocked == ({'rfl', 'decide', 'norm_num', 'omega', 'simp'} if index == 41 else set()), file
                    assert ('TextII.succInjective' in disabled) == (index == 38), file
                    needed = {35: ('Ne.symm',), 38: ('TextII.natSuccessor', 'TextII.setSuccInjective'),
                              41: ('TextII.addRecZero', 'TextII.addRecSucc'), 44: ('TextII.natInduction',)}
                    for key in needed.get(index, ()):
                        usable = items['theorems'][key]
                        assert not usable['disabled'] and not usable['locked'], (file, key)
                    if index == 41:
                        assert any(t['name'] == 'rw' and not t['locked'] for t in data['tactics']), file
                if world == 'NaiveSetTheory' and index == 27:
                    assert set(disabled) == {'TextII.' + k for k in ('russellSelf', 'russellContradiction',
                                             'noRussellObject', 'cantorNotIffNot', 'russellDirect')}, file
                    usable = items['theorems']['TextII.cantorNegOfIff']
                    assert not usable['disabled'] and not usable['locked'], file
                if world == 'ZFCAxioms' and index == 24:
                    assert disabled == {'TextII.infinityGivesEmpty', 'TextII.emptyViaInfinitySeparation'}, file
                    usable = items['theorems']['TextII.emptyExistsFromSeparation']
                    assert not usable['disabled'] and not usable['locked'], file
            if world == 'Inference':
                assert not any(t['name'] == 'classical' for t in data['tactics']), file
                assert any(t['name'] == 'by_cases' and not t['locked'] for t in data['tactics']), file
            assert data['title'] == re.search(r'^Title "(.*)"', src, re.M)[1], file
            assert data['introduction'].strip() and data['conclusion'].strip(), file
            if 'lemmas' in data:
                assert data['lemmas'] == data['theorems'], file
            sig, solution = src.split('\nStatement ', 1)[1].split(' := by\n', 1)
            lines = solution.split('\n\n', 1)[0].splitlines()
            groups, sources, branches = parse_steps(lines, file)
            proof = [row[2].strip() for row in groups]
            extras = ['(strict := true)' not in groups[sources.get(i, i)][0] for i in range(len(groups))]

            def replay(tactics, check_from=0, model=False, statement=sig):
                chunks.append(f'\n-- {world} {index}\nexample {statement} := by')
                if 'open scoped Classical\n' in src:
                    chunks.append('  classical')
                for i, tactic in enumerate(tactics):
                    if i >= check_from:
                        expected = json.dumps(tactic, ensure_ascii=False)
                        extra = int(model and extras[i])
                        chunks.append(f'  checkTextIIHint "{world}" {index} {i+1} {extra} {expected}')
                    chunks.append('  ' + tactic)

            replay(proof, model=True)
            if world == 'Sets' and index in (18, 19, 21, 22, 24):
                names = ({'h': 'claim', 'h1': 'firstEq', 'h2': 'secondEq'}
                         if index in (18, 21, 24) else {'x': 'element', 'hx': 'member'})
                alt = [re.sub(r'\b(?:'+'|'.join(names)+r')\b', lambda m: names[m[0]], t)
                       for t in proof]
                replay(alt, check_from=4 if index in (18, 21, 24) else 1)
                renamed += 1
            if world == 'OrderRelations' and index in (13, 15, 16, 17):
                # The next input example must follow the learner's chosen name.
                j = 0 if index == 16 else len(proof) - 2
                name = proof[j].split()[1]
                assert proof[j].startswith(('intro ', 'have ')), file
                alt = proof[:j] + [re.sub(r'\b' + name + r'\b', 'myFact', t) for t in proof[j:]]
                replay(alt, check_from=j + 1)
                order_renamed += 1
            if world == 'Maps' and index in (24, 34):
                # The example must use the learner's name for the assumed function equality.
                alt = [re.sub(r'\bh\b', 'sameMaps', t) for t in proof]
                replay(alt, check_from=1)
            if world == 'Bijections' and index in (18, 19, 23):
                # Replay the evaluation of a function equality with a learner's names.
                names = {'x': 'u', 'y': 'v', 'h': 'sameMaps'}
                alt = [re.sub(r'\b(?:x|y|h)\b', lambda m: names[m[0]], t) for t in proof]
                replay(alt, check_from=1)
                if index == 23:
                    # A new have-name is chosen by the learner only after seeing its hint.
                    replay([t.replace('hbad', 'impossible') for t in alt], check_from=2)
            if world == 'ImagesPreimages' and index in (5, 12, 13, 15, 22, 37):
                # ext binds a point. Later examples must use the name chosen by the learner.
                first = proof[0].split()
                assert first[0] == 'ext', file
                alt = [re.sub(r'\b' + first[1] + r'\b', 'point', t) for t in proof]
                replay(alt, check_from=1)
            if world == 'CompositionQuotients' and index in (9, 16, 20, 25, 32, 33):
                names = {9: {'h': 'onto'}, 16: {'a': 'rep', 'ha': 'proj'},
                         20: {'k': 'multiple', 'hk': 'diff'}, 25: {'heq': 'same'},
                         32: {'q': 'u', 'r': 'v', 'hqr': 'eqValues'}, 33: {'y': 'output'}}[index]
                alt = [re.sub(r'\b(?:'+'|'.join(names)+r')\b', lambda m: names[m[0]], t)
                       for t in proof]
                replay(alt, check_from=2 if index == 16 else 1)
            if world == 'FiniteInfinite' and index in (7, 22, 30, 33, 34, 40, 45):
                # After a learner introduces a name, later examples must use it.
                start, old, new = {7: (1, 'h', 'back'), 22: (3, 'x', 'point'),
                                   30: (2, 'hpos', 'positiveEq'), 33: (3, 'n', 'half'),
                                   34: (2, 'x', 'odd'), 40: (1, 'hab', 'same'),
                                   45: (1, 'h', 'onto')}[index]
                replay([re.sub(r'\b' + old + r'\b', new, t) for t in proof], check_from=start)
            if world == 'CardinalityBijections' and index in (27, 28, 33, 42, 43, 52):
                # The hidden input must refer to the actual point or equality from the previous step.
                start, old, new = {27: (1, 'a', 'point'), 28: (1, 'a', 'point'),
                                   33: (2, 'heq', 'values'), 42: (2, 'heq', 'numbers'),
                                   43: (2, 'hab', 'outputs'), 52: (2, 'h', 'codes')}[index]
                replay([re.sub(r'\b' + old + r'\b', new, t) for t in proof], check_from=start)
            if world == 'CountableSets' and index in (2, 13, 26, 27, 45, 53):
                start, old, new = {
                    2: (3, 'hab', 'same'), 13: (1, 'hab', 'same'), 26: (0, 'h', 'last'),
                    27: (2, 'hs', 'diagonal'), 45: (2, 'f', 'rank'), 53: (1, 'r', 'value')
                }[index]
                # In level 26 the initial equality is already bound in the statement.
                pattern = re.compile(r'\b' + old + r'\b')
                statement = pattern.sub(new, sig) if index == 26 else sig
                replay([pattern.sub(new, t) for t in proof], check_from=start, statement=statement)
            if world == 'UncountableSets' and index in (6, 32, 37, 38, 41, 43):
                old, new = {
                    6: ('h', 'same'), 32: ('h', 'heqInterval'), 37: ('x', 'point'),
                    38: ('h', 'hc'), 41: ('n', 'k'), 43: ('n', 'k')
                }[index]
                pattern = re.compile(r'\b' + old + r'\b')
                replay([pattern.sub(new, t) for t in proof], check_from=1)
            if world == 'CantorTheorem' and index in (6, 10, 15, 17, 27, 30, 32):
                old, new = {
                    6: ('h', 'same'), 10: ('a', 'firstPoint'), 15: ('x', 'point'),
                    17: ('x', 'row'), 27: ('x', 'bit'), 30: ('hex', 'witness'), 32: ('hi', 'inj')
                }[index]
                pattern = re.compile(r'\b' + old + r'\b')
                replay([pattern.sub(new, t) for t in proof], check_from=1)
            if world == 'NaiveSetTheory' and index in renames22:
                old, new = renames22[index]
                replay([re.sub(r'\b' + old + r'\b', new, t) for t in proof], check_from=1)
            renamed_vars = {'ZFCAxioms': renames23, 'ChoiceAxiom': renames24,
                            'NaturalConstruction': renames25, 'NumberConstruction': renames26,
                            'StructureIsomorphisms': renames27, 'BasicExercises': renames28,
                            'AdvancedExercises': renames29}.get(world, {})
            if index in renamed_vars:
                old, new = renamed_vars[index]
                pattern = re.compile(r'\b' + old + r'\b')
                # Only later hints know how the learner named the new variable.
                start = next(j + 1 for j, t in enumerate(proof) if pattern.search(t))
                alt = [pattern.sub(new, t) for t in proof]
                if world == 'BasicExercises' and index == 1:
                    # The second direction introduces a fresh ha. Only rename the first one.
                    boundary = proof.index('intro hx', start)
                    alt[boundary:] = proof[boundary:]
                if world == 'ZFCAxioms' and index == 5:
                    alt = [re.sub(r'\bh2\b', 'secondEq', t) for t in alt]
                assert start < len(proof) and alt[start:] != proof[start:], file
                replay(alt, check_from=start)
            flexible += sum(extras)
            for branch in branches:
                # Use a different learner name to test interpolation in the input example.
                alt = proof[:branch.step] + branch.tactics('studentResult') + proof[branch.step+1:]
                replay(alt, check_from=branch.step+1)
                detours += 1
            if (world, index) in saved:
                replay(['have savedStep := ' + saved[world, index]] + proof, check_from=1)
                with_saved += 1
            levels += 1
            steps += len(proof)
    assert len(advanced_keys) == 53 and introduced29.keys() == advanced_keys
    assert len(basic_keys) == 46 and introduced28.keys() == basic_keys
    assert len(structure_keys) == 53 and introduced27.keys() == structure_keys
    assert len(number_keys) == 116 and introduced26.keys() == number_keys
    assert len(natural_keys) == 55 and introduced25.keys() == natural_keys
    assert len(choice_keys) == 59 and introduced24.keys() == choice_keys
    assert len(introduced22) == 27 and len(introduced23) == 43
    assert levels == game['tile']['levels'] == len(list(DATA.glob('level__*.json')))
    assert detours >= 4 and with_saved == len(saved) and renamed == 5 and order_renamed == 4
    with tempfile.TemporaryDirectory(dir=ROOT / '.lake') as folder:
        target = Path(folder) / 'CheckHints.lean'
        target.write_text('\n'.join(chunks) + '\n', encoding='utf-8')
        subprocess.run(['lake', 'env', 'lean', str(target)], cwd=ROOT, check=True)
    print(f'PASS: {len(entries)} glossary items with descriptions and introductions.')
    print(f'PASS: {levels} levels, {steps} model steps with one strategy and one matching hidden input.')
    print(f'PASS: {entries_checked} exported inventory descriptions, caption, all world and level texts, '
          'prerequisite unlocks, theorem and tactic restrictions.')
    print(f'PASS: {flexible} extra-fact probes, {detours} renamed detours, {with_saved} saved results.')
    print(f'PASS: {len(set_items)} revised world 6 inventory entries and {renamed} proofs with renamed locals.')
    print(f'PASS: {len(operation_items)} revised world 7 and shared inventory descriptions.')
    print(f'PASS: {len(family_items)} world 8 inventory descriptions, 5 world 7 unlocks, 11 exported introductions.')
    print(f'PASS: {len(power_items)} world 9 inventory descriptions and 12 unlock positions.')
    print(f'PASS: {len(relation_items)} world 10 descriptions. World 9 disables decide only at levels 21 and 24.')
    print(f'PASS: 44 world 11 and 64 world 12 inventory descriptions, level 16 unlock and {order_renamed} renamed proofs.')
    print('PASS: 34 world 13 inventory descriptions, funext, symmetry display and 2 renamed proofs.')
    print('PASS: 43 world 14 inventory descriptions, 6 unlocks and 4 renamed proofs.')
    print('PASS: 35 world 15 inventory descriptions, 9 unlock checks and 6 renamed proofs.')
    print('PASS: 36 world 16 inventory descriptions, 9 unlock checks and 6 renamed proofs.')
    print('PASS: 50 world 17 inventory descriptions, 10 unlock checks and 7 renamed proofs.')
    print('PASS: 70 world 18 inventory descriptions, 13 unlock checks and 6 renamed proofs.')
    print('PASS: 79 world 19 inventory descriptions, 13 unlock checks and 6 renamed proofs.')
    print('PASS: 80 world 20 inventory descriptions, 17 unlock checks and 6 renamed proofs.')
    print('PASS: 32 world 21 inventory descriptions, 33 exported levels, 17 unlock checks and 7 renamed proofs.')
    print(f'PASS: {len(introduced22)} world 22 inventory descriptions and unlocks, 27 exported levels, '
          f'local restrictions and {len(renames22)} renamed proofs.')
    print(f'PASS: {len(introduced23)} world 23 inventory descriptions and unlocks, 35 exported levels, '
          f'local restrictions and {len(renames23)} renamed proofs.')
    print(f'PASS: {len(introduced24)} world 24 inventory descriptions and unlocks, 42 exported levels, '
          f'local restrictions and {len(renames24)} renamed proofs.')
    print(f'PASS: {len(introduced25)} world 25 inventory descriptions and unlocks, 44 exported levels, '
          f'local restrictions and {len(renames25)} renamed proofs.')
    print(f'PASS: {len(introduced26)} world 26 inventory descriptions and unlocks, 66 exported levels, '
          f'local restrictions and {len(renames26)} renamed proofs.')
    print(f'PASS: {len(introduced27)} world 27 inventory descriptions and unlocks, 39 exported levels, '
          f'local restrictions and {len(renames27)} renamed proofs.')
    print(f'PASS: {len(introduced28)} world 28 inventory descriptions and unlocks, 39 exported levels, '
          f'local restrictions and {len(renames28)} renamed proofs.')
    print(f'PASS: {len(introduced29)} world 29 inventory descriptions and unlocks, 37 exported levels, '
          f'local restrictions and {len(renames29)} renamed proofs.')


if __name__ == '__main__':
    main()
