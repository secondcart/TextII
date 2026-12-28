#!/usr/bin/env python3
"""Check curriculum links, proof transcription, and availability declarations (not Lean elaboration)."""
from pathlib import Path
import subprocess
import sys
import json
import re
from functools import lru_cache
from fractions import Fraction
from itertools import product
from xml.etree import ElementTree

from hint_paths import parse_steps

root = Path(__file__).resolve().parents[1]
worlds = ['Propositions', 'Connectives', 'Implications', 'Quantifiers', 'Inference', 'Sets', 'SetOperations', 'SetFamilies', 'PowersetsProducts', 'Relations', 'EquivalenceRelations', 'OrderRelations', 'Maps', 'Bijections', 'ImagesPreimages', 'CompositionQuotients', 'FiniteInfinite', 'CardinalityBijections', 'CountableSets', 'UncountableSets', 'CantorTheorem','NaiveSetTheory','ZFCAxioms','ChoiceAxiom','NaturalConstruction','NumberConstruction','StructureIsomorphisms','BasicExercises','AdvancedExercises']
root_text = (root / 'Game.lean').read_text(encoding='utf-8')
actual_worlds = re.findall(r'^import Game\.Levels\.(\w+)$', root_text, re.M)
assert actual_worlds == worlds, f'Game.lean world imports differ from checker: missing={[w for w in worlds if w not in actual_worlds]}, unexpected={[w for w in actual_worlds if w not in worlds]}; check import order and commit Game.lean'
assert 'Languages "ja"' in root_text
assert json.loads((root/'.i18n/config.json').read_text(encoding='utf-8'))['sourceLang'] == 'ja'
assert '*:Zone.Identifier' in (root/'.gitignore').read_text(encoding='utf-8').splitlines()
assert '/STATIC_CHECK.txt' in (root/'.gitignore').read_text(encoding='utf-8').splitlines()
if (root/'.git').exists():
    paths = subprocess.check_output(['git', '-C', str(root), 'ls-files', '-z']).split(b'\0')
    if (root / 'STATIC_CHECK.txt').exists():
        assert b'STATIC_CHECK.txt' not in paths, 'Do not commit generated check output'
    assert not any(b':' in p for p in paths), 'Remove Windows-incompatible paths from the Git index'
parents = {world: set() for world in worlds}
edges = re.findall(r'^Dependency (\w+) → (\w+)$', root_text, re.M)
assert len(edges) == len(set(edges)) == len(re.findall(r'^Dependency ', root_text, re.M))
for src, dest in edges:
    assert worlds.index(src) < worlds.index(dest), (src, dest)
    parents[dest].add(src)
assert all(parents[w] for w in worlds[1:]), 'Unexpected detached world'
assert parents['Relations'] == parents['Maps'] == {'PowersetsProducts'}
assert parents['ImagesPreimages'] == {'Bijections', 'OrderRelations'}
assert parents['CompositionQuotients'] == {'Bijections', 'EquivalenceRelations'}
assert parents['CantorTheorem'] == {'CardinalityBijections'}
assert parents['BasicExercises'] == {'NumberConstruction', 'StructureIsomorphisms'}
assert parents['AdvancedExercises'] == {'UncountableSets'}
metadata = '\n'.join(p.read_text(encoding='utf-8') for folder in ('Doc','Topics') for p in (root/'Game'/folder).glob('*.lean'))
registered = {kind: set(re.findall(r'^'+kind+r'Doc ([^\s]+)', metadata, re.M)) for kind in ('Tactic','Theorem','Definition')}
normalize = lambda name: name.strip('«»')
registered = {kind: {normalize(n) for n in names} for kind, names in registered.items()}
unlocked = {}
expected = []
# Check statements and tactic bodies against the actual prerequisite paths.
new_world = '\n'.join((root/'Game/Topics'/p).read_text(encoding='utf-8') for p in ('SetFamilies.lean','PowersetsProducts.lean','Relations.lean','EquivalenceRelations.lean','OrderRelations.lean','Maps.lean','Bijections.lean','ImagesPreimages.lean','CompositionQuotients.lean','FiniteInfinite.lean','CardinalityBijections.lean','CountableSets.lean','UncountableSets.lean','CantorTheorem.lean','NaiveSetTheory.lean','ZFCAxioms.lean','ChoiceAxiom.lean','NaturalConstruction.lean','NumberConstruction.lean','StructureIsomorphisms.lean','BasicExercises.lean','AdvancedExercises.lean'))
new_names = {kind: set(re.findall(r'^'+kind+r'Doc ([^\s]+)', new_world, re.M)) for kind in ('Theorem','Definition')}
for kind, names in new_names.items():
    other = '\n'.join(p.read_text(encoding='utf-8') for folder in ('Doc','Topics') for p in (root/'Game'/folder).glob('*.lean') if p.name not in ('SetFamilies.lean','PowersetsProducts.lean','Relations.lean','EquivalenceRelations.lean','OrderRelations.lean','Maps.lean','Bijections.lean','ImagesPreimages.lean','CompositionQuotients.lean','FiniteInfinite.lean','CardinalityBijections.lean','CountableSets.lean','UncountableSets.lean','CantorTheorem.lean','NaiveSetTheory.lean','ZFCAxioms.lean','ChoiceAxiom.lean','NaturalConstruction.lean','NumberConstruction.lean','StructureIsomorphisms.lean','BasicExercises.lean','AdvancedExercises.lean'))
    assert not names.intersection(re.findall(r'^'+kind+r'Doc ([^\s]+)', other, re.M)), (kind, 'duplicate new doc')
patterns = {n: re.compile(r'(?<![\w.])'+re.escape(n)+r'(?![\w])') for group in [*registered.values(), *new_names.values()] for n in group}
@lru_cache(maxsize=None)
def occurrences(text):
    return {n for n, pattern in patterns.items() if pattern.search(text)}


# Check the fields rendered as Markdown. Titles are plain text in the game.
prose_fields = re.compile(
    r'^[ \t]*(Introduction|Conclusion|Hint)\s+(?:\([^\n"]+\) )?"((?:[^"\\]|\\.)*)"', re.M
)
lean_name = re.compile(
    r"(?:[A-Za-z][A-Za-z0-9_']*|\{\w+\})(?:\.[A-Za-z_][A-Za-z0-9_'₀-₉]+)+"
    r'|\[IsEmpty\s+[^\]\n]+\]'
)


def check_prose(file, src):
    for field, body in prose_fields.findall(src):
        for line in body.splitlines():
            # Leave link destinations, inline code and the proof itself alone.
            plain = re.sub(r'`[^`]*`|\]\([^)]*\)|https?://\S+', ' ', line)
            assert '`' not in plain, (file, field, 'unpaired backtick', line)
            match = lean_name.search(plain)
            assert not match, (file, field, 'use inline code for', match[0])


def normalize_prose(text):
    return re.sub(r'[\s`]', '', text.replace('\\\\', '\\').replace(r'\"', '"'))


def check_pair(file, hint, hidden, tactic):
    visible = re.fullmatch(r'  Hint (?:\(strict := true\) )?"(.+)"', hint)
    example = re.fullmatch(r'  Hint \(hidden := true\) (?:\(strict := true\) )?"入力例　`(.+)`"', hidden)
    assert visible and visible[1].strip() and example, (file, hint, hidden)
    for text in (hint, hidden):
        assert not re.search(r'(?<![\\{])\{\s*\d+\s*\}', text), (file, 'numeric interpolation', text)
    # Undo name interpolation and literal brace escapes from the Hint string.
    code = re.sub(r"(?<!\\)\{([\w'₀-₉]+)\}", r"\1", example[1])
    code = code.replace(r'\{', '{').replace(r'\"','"').replace('\\\\','\\')
    assert code == tactic.strip(), (file, code, tactic)
    strict = '(strict := true)' in hint
    assert strict == ('(strict := true)' in hidden), (file, 'inconsistent strict flags')
    return not strict


check_prose(root / 'Game.lean', root_text)
detours = set()
flexible_pairs = 0
hints = 0
model_steps = 0
early_prompts = set()
readme = (root / 'README.md').read_text(encoding='utf-8')
curriculum = (root / 'docs/curriculum.md').read_text(encoding='utf-8')
papers = 0
changes = 0

# Compare an entry to the exercise proving it, independently of its unlock level.
introductions = {}
counts = {}
titles = {}
first_lines = {}
paper_exercises = 0
# The game uses world slugs, the companion chapters use numbered Markdown files.
chapter_links = {w.lower(): f'world{n:02}.md' for n, w in enumerate(worlds, 1)}
world_titles = {w: re.search(r'^Title "(.+?)"$',
                (root / 'Game/Levels' / (w + '.lean')).read_text(encoding='utf-8'), re.M)[1]
                for w in worlds}
generic_intro = re.compile(
    r'ここで示すのは|式を整理して|途中で.*どの条件に|終域の元を先に固定|二つの入力に対して出力が等しいと仮定'
    r'|等号の両辺を定義どおりに|左側から右側を導くとき|否定の中身を|最初に選ぶ対象と|まず手で候補を'
    r'|任意の元を一つ選び|任意演習|あらかじめ古典|各段階で仮定とゴールの対応'
    r'|左側から任意の元を一つ取り|本来説明問題|この問題は説明問題')
for number, name in enumerate(worlds, 1):
    chapter = f'world{number:02}.md'
    assert f'[{number}](https://adam.math.hhu.de/g/secondcart/textii/{name.lower()})' in curriculum, name
    assert f'](docs/{chapter})' in readme and f']({chapter})' in curriculum, chapter
    notes = (root / 'docs' / chapter).read_text(encoding='utf-8')
    sections = re.split(r'^## 第(?=\d+問　)', notes, flags=re.M)[1:]
    world = root / 'Game/Levels' / (name + '.lean')
    files = sorted((world.parent / name).glob('L*.lean'))
    assert files and len(sections) == len(files), (name, len(files), len(sections))
    world_text = world.read_text(encoding='utf-8')
    check_prose(world, world_text)
    imports = re.findall(r'^import Game\.Levels\.'+name+r'\.(\w+)$', world_text, re.M)
    assert imports == [p.stem for p in files], name
    assert not re.search(r'(?:定理|補題|命題|演習|問題|例)\s*\d+\.\d+', world_text), world
    opening = world_text.split('Introduction "', 1)[1].strip().splitlines()[0]
    assert re.search(r'か。|？', opening), (name, 'world opening question')
    summary = world_text.split('Conclusion "\n', 1)[1].split('\n"', 1)[0]
    assert summary.count('### ') >= 2, (name, 'world recap sections')
    if number <= 10:
        assert opening in notes.split('## 第1問', 1)[0], (chapter, 'opening question')
        assert '排中律' in summary, (name, 'reason for case splits')
    if name in ('PowersetsProducts', 'Bijections'):
        for target in worlds:
            if name not in parents[target]:
                continue
            index, topic = world_titles[target].split('　', 1)
            assert f'[{index}「{topic}」](../{target.lower()})' in summary, (name, target)
            for other in parents[target] - {name}:
                assert world_titles[other].split('　', 1)[0] in summary, (target, other)
    final_solution = sections[-1].split('<details>', 1)[1].split('</details>', 1)[0]
    recap_text = summary.replace('### ', '#### ').replace('\\\\', '\\').replace(r'\"', '"')
    recap_text = re.sub(r'\]\(\.\./([a-z]+)\)', lambda m: '](' + chapter_links[m[1]] + ')', recap_text)
    assert f'### 第{number}回のまとめ\n\n' + recap_text in final_solution, (world, 'summary')
    exercises = sum(
        '### 紙で考える課題' in f.read_text(encoding='utf-8') for f in files)
    answers = notes.count('<summary>紙の課題の解答例を開く</summary>')
    assert exercises == answers > 0, (chapter, 'paper exercises / answers', exercises, answers)
    paper_exercises += exercises
    counts[name] = len(files)
    active = {kind: set().union(*(unlocked[parent][kind] for parent in parents[name]))
              for kind in registered}
    unlocked[name] = active
    before = hints
    for i, file in enumerate(files, 1):
        src = file.read_text(encoding='utf-8')
        check_prose(file, src)
        assert file.name.startswith(f'L{i:02}_'), file
        assert re.search(rf'^Level {i}$', src, re.M), file
        assert re.search(r'^World "'+name+r'"$', src, re.M), file
        for tag in ('Title','Introduction','Statement','Conclusion'):
            assert re.search(r'^'+tag+r'\b', src, re.M), (file, tag)
        for kind in registered:
            for line in re.findall(r'^New'+kind+r' (.+)$', src, re.M):
                for n in line.split():
                    n = normalize(n)
                    assert n in registered[kind], (file, kind, n)
                    active[kind].add(n)
        # Use a line-oriented extraction because statements may span multiple lines.
        start = src.index('\nStatement ')+len('\nStatement ')
        goal_end = src.index(' := by\n', start)+len(' := by')
        goal = src[start:goal_end]
        body = src[goal_end+1:].split('\n\n',1)[0].splitlines()
        assert body, file
        prepared = 'open scoped Classical\n' in src[:start]
        groups, sources, branches = parse_steps(body, file)
        assert not re.search(r'(?:定理|補題|命題|演習|問題|例)\s*\d+\.\d+', src), file
        assert not any(phrase in src for phrase in ('この問題をクリアしました。','証明完了。','仮定とゴールの対応を一つずつ確認しましょう。')), file
        model_steps += len(groups)
        prompts = [groups[sources.get(j, j)][0].split('"', 1)[1] for j in range(len(groups))]
        # A shared 'exact h' prompt displays the local name of the current branch.
        # Compare the resulting strings, retaining the duplicate check for static text.
        for j, source in sources.items():
            old = re.fullmatch(r'  exact (\w+)', groups[source][2])
            new = re.fullmatch(r'  exact (\w+)', groups[j][2])
            if old and new:
                prompts[j] = prompts[j].replace('{' + old[1] + '}', '{' + new[1] + '}')
        for j, (previous, current) in enumerate(zip(prompts, prompts[1:]), 2):
            assert previous != current, (file, 'consecutive visible hints', j)
        if number <= 8:
            for prompt, _, _ in groups:
                if prompt is not None:
                    early_prompts.add(prompt.split('"', 1)[1])
        title = re.search(r'^Title "(.+)"$', src, re.M)[1]
        recap = src.split('\nConclusion "', 1)[1].strip().removesuffix('"').strip()
        assert recap.startswith(('### 紙の証明\n', '### 証明を振り返る\n')), file
        assert '証明の流れとLeanの対応' not in recap and '現在のゴールに対応する証明操作' not in recap, file
        if re.search('定理|命題|演習', title):
            assert recap.startswith('### 紙の証明'), file
        section = sections[i - 1]
        assert section.startswith(f'{i}問　{title}\n'), (file, chapter, 'title')
        intro = re.search(r'^Introduction "((?:[^"\\]|\\.)*)"', src, re.M)[1].strip()
        # The title and opening must also be distinguishable across worlds.
        first = normalize_prose(intro.splitlines()[0])
        assert first not in first_lines, (file, 'repeated opening', first_lines.get(first))
        first_lines[first] = file
        assert title not in titles, (file, 'duplicate title', titles.get(title))
        titles[title] = file
        assert not re.search(r'前問|前回', src), (file, 'use an explicit level reference')
        assert not generic_intro.search(intro), (file, 'generic introduction')
        assert normalize_prose(prompts[0].rstrip('"')) not in normalize_prose(intro), (
            file, 'introduction repeats first hint')
        for passage in {intro, *intro.split('\n\n'), *intro.splitlines()}:
            if passage.strip():
                introductions.setdefault(normalize_prose(passage), []).append((file, goal))
        assert intro.replace('\\\\', '\\').replace(r'\"', '"') in section, (file, chapter, 'introduction')
        recap_md = recap.replace('\\\\', '\\').replace(r'\"', '"')
        if ((name == 'Propositions' and i in (3, 14, 15, 16))
                or (name == 'Connectives' and 12 <= i <= 16)
                or (name == 'Implications' and i in (2, 3, 14, 15, 16, 17))
                or (name == 'Quantifiers' and i in (9, 18, 25))
                or (name == 'Inference' and i in (14, 16, 21))
                or (name == 'Sets' and i in (12, 19, 24))
                or (name == 'SetOperations' and i in (11, 13, 18))
                or (name == 'SetFamilies' and i in (11, 20, 26))
                or (name == 'PowersetsProducts' and i in (9, 14, 25, 29))
                or (name == 'Relations' and i in (15, 21, 28))
                or (name == 'EquivalenceRelations' and i in (3, 16, 25, 30))
                or (name == 'OrderRelations' and i in (16, 28, 32, 41))
                or (name == 'Maps' and i in (7, 13, 24, 31))
                or (name == 'Bijections' and i in (10, 15, 25, 31))
                or (name == 'ImagesPreimages' and i in (17, 24, 31, 37))
                or (name == 'CompositionQuotients' and i in (10, 26, 34))
                or (name == 'FiniteInfinite' and i in (16, 36, 45))
                or (name == 'CardinalityBijections' and i in (26, 36, 53))
                or (name == 'CountableSets' and i in (17, 30, 56))
                or (name == 'UncountableSets' and i in (8, 30, 44))
                or (name == 'CantorTheorem' and i in (8, 28, 33))
                or (name == 'NaiveSetTheory' and i in (12, 21, 26))
                or (name == 'ZFCAxioms' and i in (10, 23, 35))
                or (name == 'ChoiceAxiom' and i in (12, 22, 32, 42))
                or (name == 'NaturalConstruction' and i in (7, 20, 44))
                or (name == 'NumberConstruction' and i in (8, 25, 44, 63))
                or (name == 'StructureIsomorphisms' and i in (8, 16, 30, 35))
                or (name == 'BasicExercises' and i in (11, 20, 29))
                or (name == 'AdvancedExercises' and i in (5, 23, 31, 37))):
            # The exercise stays visible while both solutions can be opened independently.
            recap_md, question = recap_md.split('\n\n### 紙で考える課題\n')
            lesson, exercise = section.split('\n\n### 紙で考える課題\n\n')
            assert recap_md in lesson and lesson.endswith('</details>'), (file, 'lesson')
            prompt, answer = exercise.split('\n\n<details>\n<summary>紙の課題の解答例を開く</summary>\n\n')
            assert prompt == question and prompt.strip(), (file, 'paper exercise')
            assert re.fullmatch(r'\S.+\n\n</details>\s*', answer, re.S), (file, 'paper answer')
            if (name, i) in {('Connectives', 16), ('Implications', 3), ('Inference', 14), ('Inference', 21)}:
                # Check every row, including the intermediate columns.
                rows = [[v.strip() for v in line.strip('|').split('|')] for line in answer.splitlines()
                        if re.match(r'^\|\s*[真偽]\s*\|', line)]
                truth_table = []
                num_vars = 3 if name == 'Connectives' else 2
                for assignment in product((True, False), repeat=num_vars):
                    if name == 'Connectives':
                        p, q, r = assignment
                        values = (p, q, r, q or r, p and (q or r), p and q, p and r,
                                  (p and q) or (p and r))
                    elif name == 'Implications':
                        p, q = assignment
                        values = (p, q, not p, q if p else True, (not p) or q)
                    else:
                        p, q = assignment
                        implication = not p or q
                        if i == 14:
                            premises = implication and q
                            values = (p, q, implication, premises, not premises or p)
                        else:
                            premises = implication and not p
                            values = (p, q, implication, not p, not q, premises, not premises or not q)
                    truth_table.append(['真' if v else '偽' for v in values])
                assert rows == truth_table, (file, 'truth table')
            if name == 'AdvancedExercises':
                if i == 5:
                    # The two diagonals and the four three-point sets are exactly the exceptions.
                    points = ('00', '01', '10', '11')
                    for mask in range(16):
                        subset = [p for j, p in enumerate(points) if mask & (1 << j)]
                        if any(p[0] + q[1] not in subset for p in subset for q in subset):
                            assert '`{' + ', '.join(subset) + '}`' in answer, (file, subset)
                if i == 23:
                    assert '二進表示' in answer and '全射性' in answer and '第20回第44問' in answer, file
                if i == 31:
                    qs = [Fraction(q) for q in ('0', '1', '-1', '1/2', '2/5', '1/3')]
                    for x in ('1/3', '1/2'):
                        bits = ' | '.join(str(int(q < Fraction(x))) for q in qs)
                        assert f'| ψ({x}) | {bits} |' in answer, (file, x)
                    assert r'x\le q_n<y' in answer, file
                if i == 37:
                    assert '(world29-plane.svg)' in answer and (root/'docs/world29-plane.svg').is_file(), file
                    assert '全射' in answer and 'Schröder–Bernstein' in answer, file
            if name == 'BasicExercises':
                if i == 11:
                    assert all(part in answer for part in ('f(S ∩ T) = ∅', 'f(S) ∩ f(T) = {a}', 'g⁻¹(U) = ∅')), file
                if i == 20:
                    for n in range(1, 5):
                        assert f'| {n} | {2*n-1} | {n-1} | {2*n} | −{n} |' in answer, file
                    assert 'TextII.intCode' in answer, file
                if i == 29:
                    # Reconstruct each word by decoding the leading bit, including both orders.
                    assert '| 0 | なし | — | `[]` |' in answer, file
                    words = [[]]
                    for m in range(1, 7):
                        bit, k = ('false' if m % 2 else 'true'), (m-1)//2
                        words.append([bit, *words[k]])
                        word = ', '.join(words[m])
                        assert f'| {m} | `{bit}` | {k} | `[{word}]` |' in answer, file
                    assert '強い帰納法' in answer and '全射' in answer, file
                    assert '(world28-binary-code.svg)' in answer and (root/'docs/world28-binary-code.svg').is_file()
            if name == 'StructureIsomorphisms':
                concepts = {
                    8: ('n+1', '-n', '順序', '加法'),
                    16: ('eqOrder', 'chainOrder', '全順序性', '(world27-orders.svg)'),
                    30: ('f(1)', '全射性', 'nk=1', '-2n'),
                    35: ('第19回第46問', 'すぐ次', '稠密性', '0<k<1'),
                }
                assert all(k in answer for k in concepts[i]), (file, 'paper answer')
                if i == 16:
                    assert (root/'docs/world27-orders.svg').is_file()
            if name == 'NumberConstruction':
                key_points = {
                    8: ('a+d=b+c', 'a-b=c-d', 'b=a-t', 'crossSumIffDifference'),
                    25: ('(0, 0)', '(af)d', 'd\\ne0', 'cancelMiddle'),
                    44: ('fromBelowCauchy', 'belowSame', '10^k-1', '0.999', '定数列'),
                    63: ('incrementBound', 'upperBoundsAgree', 'approxNoSup', 'cutNoSupViaSeq', 'Archimedes'),
                }
                assert all(k in answer for k in key_points[i]), (file, 'paper answer')
                if i == 8:
                    figure = 'world26-lattice.svg'
                    assert f']({figure})' in answer, file
                    points = ElementTree.parse(root/'docs'/figure).findall('.//*[@data-a]')
                    coords = [(int(pt.attrib['data-a']), int(pt.attrib['data-b'])) for pt in points]
                    assert sorted(coords) == [(a, b) for a, b in product(range(8), repeat=2)
                                              if a - b in (-3, 2)], (file, 'lattice')
                    for t in (-3, 2):
                        row = next(line for line in answer.splitlines() if line.startswith(f'| ${t}$ |'))
                        assert [f'({a}, {b})' for a, b in sorted(coords) if a - b == t][:4] == (
                            re.findall(r'\(\d+, \d+\)', row)), (file, 'representatives')
                if i == 63:
                    # Recompute each iterate, its square and the remaining gap using exact rationals.
                    rows = [line.strip('|').split('|') for line in answer.splitlines()
                            if re.match(r'^\| \d+ \|', line)]
                    assert len(rows) == 3, (file, 'iteration count')
                    value = Fraction(1)
                    for n, row in enumerate(rows):
                        actual = [v.strip(' $').split('=')[-1] for v in row]
                        assert actual == list(map(str, [n, value, value**2, 2-value**2])), (file, 'sqrtStep table')
                        value = (2*value + 2) / (value + 2)
            if name == 'NaturalConstruction':
                key_points = {
                    7: ('{∅, {∅}, {∅, {∅}}}', r'm\in n\iff m<n', r'm\subseteq n\iff m\le n'),
                    20: ('第19問', '第20問', r'\omega_J\subseteq N', r'N\subseteq\omega_J', 'omegaInteger'),
                    44: ('F(3,2)', 's(s(3))=5', '基底', '帰納段階', 'zeroLeft'),
                }
                assert all(k in answer for k in key_points[i]), (file, 'paper answer')
                if i == 7:
                    # Reconstruct the finite ordinals and both relations in the answer tables.
                    representations = []
                    memberships = []
                    for m in range(4):
                        representations.append('∅' if m == 0 else '{' + ', '.join(representations) + '}')
                        memberships.append([('○' if m < n else '×') + '／' + ('○' if m <= n else '×')
                                            for n in range(4)])
                    rows = [[cell.strip() for cell in line.strip('|').split('|')]
                            for line in answer.splitlines() if re.match(r'^\| [0-3] \|', line)]
                    assert [(row[0], row[-1].strip("`")) for row in rows[:4]] == [
                        (str(m), value) for m, value in enumerate(representations)], (file, 'ordinal table')
                    assert rows[4:] == [[str(m), *row] for m, row in enumerate(memberships)], (file, 'membership table')
                if i == 20:
                    figure = 'world25-omega.svg'
                    assert f']({figure})' in answer and (root/'docs'/figure).is_file(), file
            if name == 'ChoiceAxiom':
                key_points = {
                    12: ('有限選択', '可算選択', '引き継ぐ'),
                    22: ('TextII.intRank (-z)', '単射性', '最小元'),
                    32: ('反対称性', '分出', 'Classical.choose', 'uniqueLeastGraph'),
                    42: ('properThreeDirect', '最大元', '有限可換環', 'Zorn', 'Krull'),
                }
                assert all(k in answer for k in key_points[i]), (file, 'paper answer')
                if i == 42:
                    figure = 'world24-maximal.svg'
                    assert f']({figure})' in answer and (root/'docs'/figure).is_file(), file
            if name == 'ZFCAxioms':
                if i == 10:
                    assert all(w in answer for w in ('{{∅}}', 'A ∈ 𝒫(A)', '⋃ A = {∅}')), file
                if i == 23:
                    figure = 'world23-successor.svg'
                    assert f']({figure})' in answer and (root/'docs'/figure).is_file(), file
                    assert all(w in answer for w in ('3 = {∅, {∅}, {∅, {∅}}}', '{2}', 'world25.md')), file
                if i == 35:
                    assert all(w in answer for w in ('靴下', '有限', 'Classical.choice', 'constantByCases', 'world24.md')), file
            if name == 'NaiveSetTheory':
                if i == 12:
                    assert all(w in answer for w in ('E x b → ¬ E x x', '¬ E x x → E x b', '排中律')), file
                if i == 21:
                    figure = 'world22-membership.svg'
                    assert f']({figure})' in answer and (root/'docs'/figure).is_file(), file
                    assert all(w in answer for w in ('R(A)=A', r'A\notin A', 'false', 'true')), file
                if i == 26:
                    assert all(w in answer for w in ('f d = D', 'R ∈ V', 'noSurjViaSeparation')), file
            if name == 'CantorTheorem':
                if i == 8:
                    for n in range(3):
                        row = ', '.join(str(m) for m in range(n+1, n+4))
                        assert f'| {n} | `{{{row}, …}}` | 入りません |' in answer, (file, n)
                    figure = 'world21-diagonal.svg'
                    assert f']({figure})' in answer and (root/'docs'/figure).is_file(), file
                    assert r'=\mathbb N' in answer and r'n\notin f(n)' in answer, file
                if i == 28:
                    for bit, neg, member, in_diag in [('false', 'true', '偽', '真'), ('true', 'false', '真', '偽')]:
                        assert f'| `{bit}` | {member} | `{neg}` | {in_diag} |' in answer, (file, bit)
                    assert all(w in answer for w in ('TextII.bitsToSet', 'TextII.diagonal', 'TextII.cantorDiagonal')), file
                if i == 33:
                    assert all(w in answer for w in ('単射性', '排中律', '選択公理', 'World21.directNoInj')), file
            if name == 'UncountableSets':
                if i == 8:
                    words = ('0000', '1111', '0101', '1010')
                    d = ''.join(str(1 - int(w[n])) for n, w in enumerate(words))
                    for n, w in enumerate(words):
                        assert f'| {n} | `{w}` | {w[n]} | {d[n]} |' in answer, (file, n)
                    assert f'`{d}`' in answer and '無限回' in answer, (file, 'eventually zero')
                if i == 30:
                    assert all(x in answer for x in (r'\frac{3}{4}', '0.0111', '1/3', '2/3')), file
                if i == 44:
                    assert all(x in answer for x in ('一点集合', 'e.symm', 'TextII.SizeLT ℕ (Set ℕ)')), file
                if i in (8, 30):
                    image = 'world20-' + ('diagonal' if i == 8 else 'intervals') + '.svg'
                    assert f']({image})' in answer and (root/'docs'/image).is_file(), (file, image)
            if name == 'CountableSets':
                if i == 17:
                    for z in range(-3, 4):
                        rank = 2*z-1 if z > 0 else -2*z
                        code = 2*z+1 if z >= 0 else -2*z
                        row = f'| {z} | {rank} | {code} |'.replace('-', '−')
                        assert row in answer, (file, row)
                if i == 30:
                    pairs = [(a, total-a) for total in range(6) for a in range(total+1)]
                    for n, (a, b) in enumerate(pairs[:15]):
                        assert f'| {a+b} | {n} | ({a}, {b}) |' in answer, (file, n)
                    assert f'**{pairs[20]}**' in answer and 'T(6)' in answer, file
                    assert 'world19-diagonals.svg' in answer and (root/'docs/world19-diagonals.svg').is_file()
                if i == 56:
                    assert all(k in answer for k in ('可算選択', 'E(q, 2k)', 'E(q, 2k + 1)', 'Classical.choice')), file
            if name == 'CardinalityBijections':
                if i == 26:
                    assert all(k in answer for k in ('Aₖ = {3k, 3k + 1}', '| 3k + 2 | 外側', '3k + 1 | 内側')), file
                    assert 'A₀ = A₁ = A* = ∅' in answer and 'h(n) = n' in answer, (file, 'identity g')
                if i == 36:
                    assert 'A₀ = (1/2, 1)' in answer and 'h(1/2) = 1、h(0) = 0' in answer, (file, 'endpoints')
                    assert 'world18-interval.svg' in answer and (root/'docs/world18-interval.svg').is_file()
                if i == 53:
                    assert 'r(z) = TextII.intCode (-z)' in answer and 'r(h(2k + 1))' in answer, (file, 'inverse')
            if name == 'FiniteInfinite':
                if i == 16:
                    assert 'Fin 4' in answer and 'm ≤ 3' in answer, (file, 'count occupied nests')
                if i == 36:
                    assert 'n + 1' in answer and 'm − 1' in answer, (file, 'hotel inverse')
                if i == 45:
                    assert 'p(y + 1) = y' in answer and 'p(0) = p(1)' in answer, (file, 'predecessor')
            if name == 'CompositionQuotients':
                if i == 10:
                    fig = 'world16-composition.svg'
                    assert f']({fig})' in answer and (root / 'docs' / fig).is_file(), file
                if i == 26:
                    assert '`n ∣ m`' in answer and '`m ∣ n`' not in answer, (file, 'divisibility direction')
                if i == 34:
                    rows = [[cell.strip() for cell in line.strip('|').split('|')]
                            for line in answer.splitlines() if line.startswith('|')][2:]
                    assert rows == [[str(a), f'{{−{a}, {a}}}' if a else '{0}', str(a*a)]
                                    for a in range(4)], (file, 'square classes')
            if name == 'ImagesPreimages' and i == 17:
                figure = 'world15-preimages.svg'
                assert f']({figure})' in answer and (root / 'docs' / figure).is_file(), file
                rows = [[cell.strip() for cell in line.strip('|').split('|')]
                        for line in answer.splitlines() if line.startswith('|')][2:]
                assert rows == [['`{4}`', '`{−2, 2}`', '`{4}`'],
                                ['[1, 4]', '[−2, −1] ∪ [1, 2]', '[1, 4]'],
                                ['[−4, −1]', '∅', '∅']], (file, 'preimage table')
            if name == 'Bijections' and i in (25, 31):
                rows = [[v.strip() for v in row.strip('|').split('|')] for row in answer.splitlines()
                        if row.startswith('|')][2:]
                domains = ([('ℤ', 'ℤ'), ('ℝ', 'ℝ'), ('ℤ', '偶数全体')] if i == 25 else
                           list(product(('ℝ', '[0, ∞)'), repeat=2)))
                assert [tuple(r[:2]) for r in rows] == domains, (file, 'map domains')
                marks = ['○×', '○○', '○○'] if i == 25 else ['××', '×○', '○×', '○○']
                assert [''.join(r[2:4]) for r in rows] == marks, (file, 'injective/surjective')
            if (name, i) == ('Maps', 7):
                rows = re.findall(r'^\| [^|]+ \| ([01]) \| ([01]) \| ([○×]) \| ([○×]) \|$', answer, re.M)
                assert sorted((a, b) for a, b, _, _ in rows) == list(product('01', repeat=2)), file
                for a, b, injective, surjective in rows:
                    assert injective == ('○' if a != b else '×'), file
                    assert surjective == ('○' if {a, b} == {'0', '1'} else '×'), file
            if (name, i) == ('Maps', 24):
                rows = re.findall(r'^\| (-?\d+) \| (\d+) \| (\d+) \|$', answer.replace('−', '-'), re.M)
                assert [tuple(map(int, row)) for row in rows] == [
                    (x, (x + 1) ** 2, x ** 2 + 1) for x in (0, 1, -1)], (file, 'composition table')
            if (name, i) == ('Sets', 24):
                rows = re.findall(r'^\| `([^`]+)` \| ([真偽]) \| (.+) \|$', answer, re.M)
                assert [(claim, value) for claim, value, _ in rows] == [
                    ('1 ∈ A', '真'), ('{1} ∈ A', '偽'), ('{1} ⊆ A', '真'),
                    ('∅ ⊆ A', '真'), ('∅ ∈ A', '偽')], (file, 'membership table')
        else:
            assert recap_md in section, (file, chapter, 'recap')
        # Keep the counterexample and witness out of the initial, always-visible guidance.
        if name == 'Relations':
            # Check the full visible sequence, including the strict hints before have.
            # Remove references to earlier exercises and normalize interpolated names.
            guidance = re.sub(r'第\d+問', '', '\n'.join([intro, *prompts])).replace('{', '').replace('}', '')
            clues = {
                13: r'\d', 16: r'3', 18: r'1', 19: r'k\s*[*×·]\s*l',
                20: r'\d', 21: r'\d', 22: r'[-−]\s*[12]', 23: r'0',
                24: r'[-−]\s*k', 25: r'\d', 26: r'k\s*\+\s*l', 27: r'\d',
            }
            if i in clues:
                assert not re.search(clues[i], guidance), (file, 'visible witness or counterexample')
            if 23 <= i <= 26:
                assert title.startswith('差が偶数となる関係：'), (file, 'relation missing from title')
        if name == 'EquivalenceRelations':
            proof11 = [tactic.strip() for _, _, tactic in groups]
            assert not any('fun {' in t or 'apply Set.ext' in t for t in proof11), file
            if i in (1, 7, 20):
                assert [t.split()[0] for t in proof11] == [
                    'constructor', 'exact', 'intro', 'exact', 'intro', 'exact'], (file, 'implicit binders')
            if i in (10, 22, 23, 26, 31, 33):
                assert any(t.startswith('ext ') for t in proof11), file
            guidance = re.sub(r'第\d+[回問]', '', '\n'.join([intro, *prompts])).replace('{', '').replace('}', '')
            clues = {
                2: r'[-−]\s*1', 4: r'\b0\b', 5: r'[-−]\s*k|証人の符号',
                6: r'k\s*\+\s*l|証人の和', 12: r'\b1\b|証人は1', 24: r'[-−]\s*1',
            }
            if i in clues:
                assert not re.search(clues[i], guidance), (file, 'visible witness')
            assert '途中で使う' not in guidance, (file, 'generic hint')
            if i in (24, 25):
                b = 4 if i == 24 else 2
                assert all(t in intro for t in (f'⟦1⟧ = ⟦{b}⟧', f'1 ≈ {b}', f'TextII.modRel 3 1 {b}')), file
            if i in (32, 33):
                assert 'ブロック族' in title, file
        if name == 'OrderRelations':
            tactics = [t.strip() for _, _, t in groups]
            guidance = '\n'.join([intro, *prompts])
            assert not prepared and '本文177ページ' not in guidance, file
            assert '途中で使う' not in guidance and 'あらかじめ古典論理' not in guidance, file
            assert not any(re.search(r'\bfun\b|▸', t) for t in tactics), (file, 'unexplained proof term')
            if i in (11, 13, 17, 30, 32):
                name_of_tactic = 'by_cases' if i < 30 else 'by_contra'
                assert name_of_tactic in intro and '排中律' in intro and '排中律' in recap, file
                assert any(t.startswith(name_of_tactic + ' ') for t in tactics), file
            if i in (2, 4, 29):
                j = next(j for j, t in enumerate(tactics) if t.startswith('refine ⟨'))
                assert 'か。' in prompts[j], (file, 'ask for a witness')
                clue = {2: r'商として\s*1|1\s*倍|⟨1,', 4: r'積|[k}]\s*[*×]\s*[{l]',
                        29: r'中点|平均|/\s*2'}[i]
                assert not re.search(clue, '\n'.join([intro, *prompts[:j+1]])), (file, 'witness revealed')
            if i == 15:
                assert goal.startswith(': ¬ (') and '⊆' in goal, (file, 'non-inclusion')
            if i == 16:
                assert '¬ TextII.GreatestIn' in goal and 'TextII.omitTwoNotSubset' in src, file
                fig = 'world12-hasse.svg'
                assert f']({fig})' in answer and (root/'docs'/fig).is_file(), file
            if i in (25, 27, 36, 38):
                assert 'Or.inl rfl' in intro and 'Or.inr rfl' in intro, file
            if i in (25, 27):
                assert '`Set ℕ` 全体' in intro, file
        guidance = '\n'.join([title, intro, *prompts])
        forbidden = re.search(r'途中で使う|第\d+ワールド|(?:補充|補充演習[A-ZＡ-Ｚ]?|準備|補足|発展)：|\bcalc\b', guidance)
        assert not forbidden, (file, 'review visible wording', forbidden[0])
        if name == 'Bijections':
            tactics = [t.strip() for _, _, t in groups]
            if i == 5:
                assert tactics[2] == 'ext y', file
            if i in (18, 19, 23):
                assert 'congrFun ' in tactics[1] and 'congrArg' not in tactics[1], file
            if i in (13, 14, 15, 20, 32):
                assert '選択公理' in (intro if i == 13 else recap), file
            # Only inspect the guidance available before choosing the witness.
            clues = {
                4: r'[/÷]\s*2|2\s*で割', 11: r'[/÷]\s*2|2\s*で割',
                6: r'[−-]\s*1', 7: r'[−-]\s*1', 8: r'[−-]\s*1',
                23: r'\btrue\b', 25: r'(?<!\d)1(?!\d)',
                28: r'平方根|√|Real\.sqrt', 30: r'平方根|√|Real\.sqrt'}
            if i in clues:
                guidance = re.sub(r'第\d+[回問]', '', '\n'.join([intro, *prompts[:2]]))
                assert not re.search(clues[i], guidance), (file, 'witness revealed')
        if name == 'Maps':
            tactics = [t.strip() for _, _, t in groups]
            assert '途中で使う' not in ''.join(prompts) and '第10ワールド' not in intro, file
            if i in (13, 20, 28, 29):
                assert tactics[0] == 'ext y', file
            if i in (11, 16, 24, 34):
                assert not any(re.search(r'\bfun\b', t) for t in tactics), file
            if i in (16, 24, 34):
                assert any('congrFun ' in t for t in tactics), file
            if i in (13, 24, 28, 29, 30, 34):
                # Check just the guidance available before the learner chooses an input.
                j = next(j for j, t in enumerate(tactics)
                         if t.startswith('refine ⟨') or 'congrFun ' in t)
                clue = (r'平方根|√|Real\.sqrt' if i in (13, 28, 29) else
                        r'入力(?:に|を|は|として)?\s*[01]|congrFun\s+\S+\s+[01]\b|[−-]1\s*(?:と|を|,)|1\s*と\s*[−-]1')
                assert 'か。' in prompts[j], (file, 'ask for an input')
                assert not re.search(clue, '\n'.join([intro, *prompts[:j+1]])), (file, 'input revealed')
        if name == 'Propositions' and i == 4:
            clue = r'Nat\.prime_two|Nat\.Prime\s+2\b|反例は\s*2|2\s*[はが]\s*素数|2\s*を使いましょう'
            assert not re.search(clue, '\n'.join([intro, *prompts[:2]])), (file, 'counterexample')
        if name == 'Propositions' and i == 16:
            assert not re.search(r'3\s*[/／⁄]\s*2|1\.5', intro + prompts[0]), (file, 'witness')
        if name == 'Connectives' and i == 6:
            assert 'Classical.em' in active['Theorem'], (file, 'alternative proof locked')
        if name == 'Connectives' and i == 11:
            assert not re.search(r'2\s*は偶数|反例は\s*2|2\s*を選', '\n'.join([intro, *prompts[:2]])), file
        if name == 'Implications' and i in (6, 15, 17):
            # Keep the witness in the hidden inputs and the post-level recap.
            for line in (intro, *prompts):
                prose = re.sub(r'第2[回問]|\^\s*2\b', '', line)
                assert not re.search(r'[2２]|1\s*(?:\+|＋|と)\s*1', prose), (file, 'counterexample', line)
        if name == 'Quantifiers':
            clues = {8: r'\+\s*1|1\s*を足', 9: r'y\s*>\s*y|候補自身|自分自身を代入',
                     17: r'[-−]\s*x|符号を反転|加法逆元'}
            if i in clues:
                assert not re.search(clues[i], '\n'.join([intro, *prompts])), (file, 'witness')
            if i in (12, 13, 19, 20):
                assert '排中律' in recap and not re.search('第[一二]式', intro), file
            if i in (19, 20):
                assert {'Set.univ'} <= active['Definition'], file
                assert {'Set.forall_mem_univ', 'Set.exists_mem_univ'} <= active['Theorem'], file
            if i in (22, 23):
                assert '↑n' in intro and 'n.val' in intro, (file, 'coercion display')
        if name == 'Inference':
            assert not prepared and 'classical' not in active['Tactic'], (file, 'classical setup')
            assert not re.search(r'第\d+ワールド', src), (file, 'world reference')
            if i == 2:
                rows = re.findall(r'^\| `(true|false)` \| `(true|false)` \| `(true|false)` \|$', intro, re.M)
                assert rows == [(str(p).lower(), str(q).lower(), str(not p or q).lower())
                                for p, q in product((True, False), repeat=2)], (file, 'Bool table')
            if i in (3, 14, 21):
                early = '\n'.join([intro, *prompts[:2]])
                clues = (r'[PQ]\s*(?:[=＝]|には?|を|が|は)\s*(?:真|偽|True|False)'
                         r'|前提を[真偽]、結論を[偽真]|(?:True False|False True)|6\s*は偶数')
                assert not re.search(clues, early), (file, 'counterexample')
                assert not any(re.search(r'\bfun\b', step) for step in body), (file, 'unexpected lambda')
            if i in (16, 17, 19):
                assert '排中律' in recap, (file, 'excluded middle')
            if i == 19:
                assert 'impAsOr' not in intro + ''.join(prompts), (file, 'theorem name revealed')
            if i == 20:
                assert '(P → Q) → (Q → R) → P → R' in goal, (file, 'forward reasoning')
        if name == 'Sets':
            proof = [row[2].strip() for row in groups]
            if i == 12:
                assert '排中律' in recap and proof.count('by_contra hn') == 2, (file, 'classical reasoning')
                assert not any(re.search(r'\(x[+−-]2\)²|2−x と x\+2|4−x²', text) for text in prompts), (file, 'formula revealed')
            if i == 15:
                assert proof == ['change ({1} : Set ℤ) = {1}', 'rfl'], (file, 'singleton equality')
                assert '`({1} : Set ℤ) ∈ ({1, 2} : Set ℤ)` は型エラー' in intro, (file, 'type error')
            if i in (16, 17, 18, 19, 20, 21, 22, 24):
                start = ['unfold TextII.mixed' + ('C' if i < 20 else 'A'),
                         'rw [Set.mem_insert_iff, Set.mem_singleton_iff]']
                if i in (18, 21, 24):
                    assert proof == start + ['intro h', 'rcases h with h1 | h2', 'cases h1', 'cases h2'], (file, 'nonmembership branches')
                else:
                    assert proof[-4:] == start + ['right' if i in (17, 19) else 'left', 'rfl'], (file, 'membership equality')
            if i == 23:
                assert '第13問' in intro and '左側から任意の元' not in intro, (file, 'uses previous theorem')
        if (name, i) == ('Inference', 21):
            assert '`¬ True` に `True.intro` を渡して' in recap, (file, 'application direction')
        papers += int('### 紙の証明' in src)
        changes += int(any(s.startswith('  change ') for s in body))
        steps = ['  classical'] if prepared else []
        for kind, names in new_names.items():
            for n in names.intersection(occurrences(goal)):
                assert n in active[kind], (file, n, 'new declaration in statement not yet unlocked')
        if (name, i) == ('CompositionQuotients', 11):
            assert '`s.r a b`' in intro and '`s a b`' in intro, file
        if name in ('CountableSets', 'UncountableSets', 'CantorTheorem', 'NaiveSetTheory', 'ZFCAxioms', 'ChoiceAxiom', 'NaturalConstruction', 'NumberConstruction', 'StructureIsomorphisms', 'BasicExercises', 'AdvancedExercises'):
            tactics = [t.strip() for _, _, t in groups]
            # BasicExercises has descriptive names ending in Exercise, without a textbook number.
            label = file.stem.removesuffix('Exercise') if name == 'BasicExercises' else file.stem
            assert 'Exercise' not in label and not re.search(r'exercise(?:19|20|21)_|cantorExercise', src), file
            # Levels 13 and 15 pass a predicate to Unrestricted.
            if name == 'NaiveSetTheory' and i in (13, 15):
                assert any('h (fun x =>' in t for t in tactics), file
            elif name == 'NaturalConstruction' and i == 27:
                # The induction principle takes a predicate on U.
                assert any('TextII.omegaInduction z s I hI (fun n =>' in t for t in tactics), file
            elif name == 'ChoiceAxiom' and i in (10, 11):
                # Fin.cases needs its motive. The induction step reindexes the tail.
                assert not any('apply Set.ext' in t for t in tactics), file
            else:
                assert not any('fun ' in t or t == 'apply Set.ext' for t in tactics), file
        if name == 'AdvancedExercises':
            assert not re.search(r'講座では|本問が使用を認め|このゲームの|既習の商写像|well-definedness|新たに仮定', intro), file
            assert not re.search(r'(?:である|となる|従う|得られる|分かる|成り立つ|できる|一致する|得る|とする)。', recap), file
            old_inj, old_surj, old_bij = ('TextII.quotientToRange' + k for k in ('Injective', 'Surjective', 'Bijective'))
            restrictions = {6: {'TextII.descendOnRep'}, 14: {old_inj, old_bij}, 15: {old_surj, old_bij},
                            16: {old_inj, old_surj, old_bij}, 37: {'TextII.planeLineSameSize'}}
            banned = {k for line in re.findall(r'^DisabledTheorem (.+)$', src, re.M) for k in line.split()}
            assert banned == restrictions.get(i, set()), file
            tools = {5: 'ext ⟨a, b⟩', 13: 'congrArg Subtype.val', 14: 'TextII.descendInjIff',
                     15: 'TextII.descendSurjIff', 22: 'congrArg SetLike.coe', 24: 'congrArg Prod.fst',
                     30: 'congrFun h n', 35: 'congrArg Prod.snd', 36: 'TextII.ternaryInj',
                     37: 'TextII.schroederBernstein'}
            if i in tools:
                assert any(tools[i] in t for t in tactics), file
            if i == 37:
                assert all(k in summary for k in ('直積', '商型', '有限部分集合', '比較列', '三進級数',
                                                   'Schröder–Bernstein', '排中律', 'Classical.choose',
                                                   'Equiv.ofBijective', 'lt_trichotomy')), world
        if name == 'BasicExercises':
            assert not re.search(r'記述式の翻訳|補充演習|一つ前の問題|自然数は1から始まります', intro), file
            assert not re.search(r'(?:である|となる|従う|得られる|分かる|成り立つ|できる|一致する|得る|とする)。', recap), file
            restrictions = {5: 'imageInterOfInjective', 8: 'imagePreimageSubset', 9: 'imagePreimageOfSurjective',
                            31: 'cantorNoEquiv', 32: 'noRussellObject', 39: 'negNotMonotone'}
            expected_bans = ['TextII.' + restrictions[i]] if i in restrictions else []
            assert re.findall(r'^DisabledTheorem (.+)$', src, re.M) == expected_bans, file
            if i == 16:
                assert 'have hv := congrArg Subtype.val h' in tactics, file
            if i in (21, 22):
                assert 'infer_instance' in recap and ('有限' if i == 21 else '可算') in recap, file
            if i == 31:
                assert 'exact TextII.cantorNoSurj e e.surjective' in tactics, file
            if i == 32:
                assert 'by_cases hmem : E R R' in tactics and '共通のヒント' not in src, file
                assert '第22回第27問' in recap and '排中律' in recap, file
            if i == 39:
                assert '¬ Monotone TextII.negEquiv' in goal, file
                assert '第29回「発展演習」' in summary and '排中律' in summary, world
        if name == 'StructureIsomorphisms':
            if i in (5, 23, 26, 27, 33, 35):
                assert recap.startswith('### 紙の証明\n'), file
                assert not re.search(r'(?:である|となる|従う|得られる|分かる|成り立つ|できる|一致する|得る|とする)。', recap), file
            if i in (5, 26):
                visible_before_example = re.sub(r'第\d+[回問]', '', '\n'.join([intro, *prompts[:2]]))
                assert not re.search(r'(?<!\d)[0０](?!\d)|零' if i == 5 else r'(?<!\d)[1１](?!\d)', visible_before_example), (file, 'example inputs')
            if i in (13, 14):
                assert ' id ' in goal and 'fun ' not in goal, file
            if i == 19:
                assert 'have hv := congrArg Subtype.val h' in tactics, file
            if i == 39:
                assert 'DisabledTheorem TextII.intEvenAddIso' in src, file
                assert all(k in summary for k in ('保存', '反映', '全順序', '最小元', '反射性・対称性・推移性', '単位元',
                                                  'LinearOrder', 'Classical.choice', '第26回', '第28回')), world
        if name == 'NumberConstruction':
            assert not re.search(r'発展：|既習の結果|あらかじめ古典|ここで示すのは', title + guidance), file
            if i in (3, 4, 7, 8, 12, 14, 17, 22, 25, 31, 35, 44, 45, 49, 50, 51, 52, 54, 60):
                assert recap.startswith('### 紙の証明\n'), file
                assert not re.search(r'(?:である|となる|従う|得られる|分かる|成り立つ|できる|一致する|得る)。', recap), file
            if i == 1:
                assert 'at h' not in intro, file
            if i == 3:
                assert 'at h' in intro and 'rw [TextII.intRel_iff] at h' in tactics, file
            if i == 34:
                assert 'TextII.RatCauchy (TextII.constRawSeq a)' in goal, file
                assert 'TextII.constRawSeq' in active['Definition'] and 'TextII.constSeq' not in active['Definition'], file
                assert 'TextII.constCauchy' not in active['Theorem'] and 'DisabledTheorem TextII.constCauchy' in src, file
                assert all('TextII.constSeq' not in t and 'TextII.constCauchy' not in t for t in tactics), file
            if i == 35:
                assert {'TextII.constSeq', 'TextII.CauchySeq'} <= active['Definition'], file
                assert 'TextII.constCauchy' in active['Theorem'], file
            if i == 63:
                assert '仮定' in intro and 'hNoSquare' in intro and '排中律' in recap, file
                assert 'hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2' in goal, file
            if i == 66:
                assert 'DisabledTheorem TextII.ratToMyRealInj' in src, file
                assert all(k in summary for k in ('交差和', '交差積', 'Quotient.liftOn₂', '分母', 'Cauchy',
                                                   'Dedekind', '上界', '単射', 'Quot.sound', 'Classical.choice',
                                                   '第27回', '第28回')), world
        if name == 'NaturalConstruction':
            assert not prepared and not re.search(r'前のワールド|前問|先ほど|あらかじめ古典', guidance), file
            if i in (5, 6, 7, 10, 18, 20, 25, 26, 27, 30, 34, 41, 44):
                assert recap.startswith('### 紙の証明\n'), file
                assert not re.search(r'(?:である|となる|従う|得られる|分かる|成り立つ|できる|一致する|得る)。', recap), file
            reference = {1: '第23回第21問', 10: '第9問', 27: '第24問', 36: '第23回第28問', 37: '第33問'}
            if i in reference:
                assert reference[i] in guidance, (file, 'explicit reference')
            disabled = {k for line in re.findall(r'^DisabledTheorem (.+)$', src, re.M) for k in line.split()}
            blocked = {k for line in re.findall(r'^DisabledTactic (.+)$', src, re.M) for k in line.split()}
            assert blocked == ({'rfl', 'decide', 'norm_num', 'omega', 'simp'} if i == 41 else set()), (file, 'recursion restrictions')
            if i == 35:
                assert '排中律' in recap and 'by_contra hn' in tactics and any('Ne.symm hn' in t for t in tactics), file
            if i == 36:
                assert '正則性' in recap and '対の公理' in recap, file
            if i == 38:
                assert disabled == {'TextII.succInjective'}, (file, 'model restriction')
                assert not disabled.intersection(occurrences('\n'.join(tactics))), file
                assert any('TextII.natMem x y ∧ TextII.natMem y x' in t for t in tactics), file
                assert any('TextII.setSuccInjective TextII.natMem Nat.succ TextII.natSuccessor' in t for t in tactics), file
            if i == 41:
                assert tactics == ['rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]'], file
            if i == 44:
                assert all(k in intro for k in ('第24問', 'ω', 'ℕ', 'TextII.natInduction')), file
                assert all(k in summary for k in ('後者', '最小', '帰納法', '正則性', '排中律', '再帰', '第26回')), world
        if name == 'ChoiceAxiom':
            assert not re.search(r'補充演習|発展：|このゲームの簡略例|前問|あらかじめ古典', guidance), file
            assert prepared == (i == 13), (file, 'scoped Classical for Nat.find only')
            if i in (12, 16, 17, 18, 20, 22, 27, 30, 31, 32, 42):
                assert recap.startswith('### 紙の証明\n'), file
                assert not re.search(r'(?:である|となる|従う|得られる|分かる|成り立つ|できる|存在する)。', recap), file
            if i in (2, 40):
                visible = re.sub(r'第\d+[回問]', '', guidance)
                clue = r'[1１一]\s*(?:と|、|,)\s*[3３三]|[13１３]\s*を選' if i == 2 else r'[23２３二三]\s*(?:[+＋]|は|を選|を取|の倍数なので)'
                assert not re.search(clue, visible), (file, 'example revealed before input')
            if i in (6, 11, 28, 35, 41):
                previous = {6: 5, 11: 10, 28: 27, 35: 24, 41: 24}[i]
                assert f'第{previous}問' in guidance, file
            if i == 4:
                assert tactics[0] == 'refine ⟨Empty.elim, ?_⟩', file
            if i in (5, 6, 15, 29):
                assert 'Classical.choose' in recap, file
            if i == 13:
                assert 'Nat.find' in recap and '古典論理' in recap, file
            if i in (27, 41):
                assert '排中律' in recap and 'by_cases' in recap, file
            if i == 41:
                assert 'exact TextII.chainUnionProper C hSub hC hne' in tactics, file
            if i == 42:
                assert all(k in summary for k in ('空集合', '有限選択', '可算選択', '整列順序', '極大元', '最大元',
                           '鎖', 'イデアル', 'Classical.choose', 'Nat.find', 'by_cases', 'Zorn', '選択公理')), world
        if name == 'ZFCAxioms':
            assert not re.search(r'補充演習|この問題の結果|前回(?:定義|証明)', guidance), file
            if i in (13, 14, 15, 25, 28):
                assert recap.startswith('### 紙の証明\n'), file
                assert not re.search(r'(?:である|となる|作る|共有する|反する|得る|従う|得られる|一致する|成り立つ)。', recap), file
            if i == 2:
                assert tactics == ['exact Set.ext h'], file
            if i == 5:
                assert 'rcases (hC x).mp hx with h1 | h2' in tactics and sources.get(7) == 6, file
                assert '(strict := true)' in groups[5][0], file
            if i in (11, 13, 29):
                reference = {11: '第22回第1問', 13: '第22回第21問', 29: '第28問'}[i]
                assert any(reference in msg for msg in prompts), file
            if i == 24:
                assert tactics == ['rcases hInf with ⟨I, -⟩', 'exact TextII.emptyExistsFromSeparation E I hSep'], file
                assert '分出' in intro and '第16問' in prompts[-1], file
            if i == 32:
                assert 'hRange' in intro and '置換' in intro, file
            if i in (33, 34, 35):
                assert 'Classical.choice' in recap, file
            if i == 35:
                assert tactics[0] == 'refine ⟨id, ?_⟩', file
                assert all(k in summary for k in ('外延性', '分出', '置換', '無限公理', '正則性',
                           'Set α', 'Classical.choice', '../choiceaxiom', '../naturalconstruction')), world
        if name == 'NaiveSetTheory':
            assert not re.search(r'補充演習|この問題から|本来説明問題', guidance), file
            if i == 9:
                assert 'Set.mem_univ' in tactics[-1], file
            if i in (10, 13, 16):
                assert ('存在' in intro if i != 13 else '公理図式' in intro), file
            if i in (11, 12, 18, 19, 20, 27):
                assert '排中律' in recap, file
            if i in (14, 17, 20, 21, 26, 27):
                assert recap.startswith('### 紙の証明\n'), file
                proof_text = recap.split('### 紙で考える課題')[0]
                assert not re.search(r'(?:である|となる|存在する|仮定する|得られる|従う|矛盾する|作れる)。', proof_text), file
            if i == 26:
                assert any('第20問' in msg for msg in prompts) and 'hSep' in intro, file
            if i == 27:
                assert '第11問' in intro and '第21回第4問' in intro, file
                assert any('TextII.cantorNegOfIff' in t for t in tactics) and any('.mpr' in t for t in tactics), file
                assert all(k in summary for k in ('型', '無制限な内包', 'Russell', 'R(A) ∉ A', '普遍集合', '排中律')), world
        if name == 'CantorTheorem':
            assert not prepared and 'この性質の前半' not in src, file
            if i in (15, 17, 27):
                assert tactics[0] == 'ext x' and len(tactics) == 2, file
            if i in (14, 15, 16):
                assert '空の型' in title and 'Empty' in intro + recap, file
            if i in (17, 27):
                visible = '\n'.join((intro, *prompts))
                assert not re.search(r'(?:2|two|true)`?\s*(?:だけ|のみ)|\{(?:2|two|true)\}', visible), file
            if i == 12:
                assert '第8問' in prompts[-1] and '型 に' not in prompts[0], file
            if i in (5, 8, 29, 33):
                assert '排中律' in intro + recap, file
            if i == 30:
                assert 'Classical.choose' in recap and '単射' in recap, file
            if i == 32:
                assert '第22回' in intro and 'Russell' in intro, file
            if i == 33:
                assert all(w in summary for w in ('対角集合', '一点集合', 'Empty', '宇宙レベル',
                                                   '排中律', 'Classical.choose', '復号写像')), world
        if name == 'UncountableSets':
            assert '三進符号' not in src and '不一致の成分の不一致' not in src, file
            if i in (37, 41, 43):
                assert tactics[0] == ('ext x' if i == 37 else 'ext n'), file
            if i == 6:
                assert 'congrFun h n' in tactics[1], file
            if i == 32:
                assert 'congrArg Subtype.val h' in tactics[1], file
            if i == 10:
                assert all(k in intro for k in ('`true`', '0 と 2', '第11〜22問', '証明済み')), file
            if i == 34:
                assert '第19回第44問' in intro, file
            if i in (7, 8, 37, 40):
                assert {7: '排中律', 8: '古典論理', 37: '排中律', 40: '古典論理'}[i] in recap, file
            if i == 44:
                assert all(k in summary for k in ('第7問', '第8問', '第37問', '第29回', 'Classical.choice')), world
        if name == 'CountableSets':
            if i == 46:
                assert '例えば' in recap, file
            if i in (29, 46):
                witness, clue = {
                    29: ('exact ⟨(0, 0)', r'[（(]\s*0\s*[,，]\s*0\s*[）)]|原点'),
                    46: ('refine ⟨(a + b)', r'中点|平均|同じだけ離れ|[+＋].*[/÷]\s*2')
                }[i]
                j = next(k for k, t in enumerate(tactics) if t.startswith(witness))
                assert not re.search(clue, '\n'.join([title, intro, *prompts[:j+1]])), (file, 'witness revealed')
            if i == 24:
                assert all(k in recap for k in ('by_contra', 'by_cases', '排中律', '判定可能')), file
            if i in (26, 27):
                assert not any(t.startswith('change ') for t in tactics) and tactics[-1] == 'omega', file
            if i in (31, 32):
                assert 'Nat.find' in recap and '古典' in recap, file
            if i in (47, 54, 56):
                assert '可算選択' in recap, file
            if i == 51:
                assert 'ℕ × Fin 3' in title, file
            if i == 53:
                assert tactics[0] == 'ext r', file
            if i == 56:
                assert 'Classical.choice' in recap and '第54問' in intro, file
        if name == 'CardinalityBijections':
            tactics = [t.strip() for _, _, t in groups]
            assert not prepared and 'Exercise' not in file.stem, file
            assert not re.search(r'後者写像|この性質|あらかじめ古典|指定通り|必要な仮定をそろえて', src), file
            assert not any('fun ' in t or t == 'apply Set.ext' for t in tactics), file
            if i == 10:
                assert 'A₀' in intro and '`A*`' in intro and '星印の集合' in intro, file
            if i in (14, 15, 20, 25):
                assert '排中律' in recap, file
            if i in (2, 6, 36, 39, 43):
                assert '古典的選択' in recap, file
            if i == 16:
                assert '選択公理' in recap and 'Classical.choose_spec' in src, file
            if i in (27, 28):
                assert tactics[0] == 'ext a', file
            if i in (24, 27, 28):
                # Membership of g b and the hypothesis of the induction step must
                # remain visible. Do not supply the witness in the guiding text.
                step, clue = {
                    24: ('refine ⟨g b', r'a\s*=\s*g|g[} ]*\(?[{]?b\)?[}]?\s*を(?:入力|原像|証人)'),
                    27: ('exact ⟨a - 1', r'a[}]?\s*[-−]\s*1|Nat\.pred'),
                    28: ('refine ⟨2 * n', r'2\s*[*×]?\s*[{]?n')
                }[i]
                j = next(k for k,t in enumerate(tactics) if t.startswith(step))
                assert not re.search(clue, '\n'.join([intro, *prompts[:j+1]])), (file, 'witness revealed')
            if i == 32:
                assert not re.search(r'交換|入れ替|2\s*\*?\s*n', title + intro), (file, 'swap revealed')
            if i == 43:
                assert tactics[0].count('∘') == 2, (file, 'composition')
            if i == 53:
                assert '正の自然数と整数' in title and 'TextII.PosNat' in goal, file
        if name == 'FiniteInfinite':
            tactics = [t.strip() for _, _, t in groups]
            assert 'Exercise' not in file.stem, file
            assert not re.search(r'講座と同様|この性質|後者写像|検証は別途|方針に従い', src), file
            assert not any('fun ' in t or t == 'apply Set.ext' for t in tactics), file
            if i in (5, 24, 27, 36, 41, 42):
                assert '古典的選択' in recap, file
            if i in (16, 35):
                assert 'Classical.choice' in recap, file
            if i == 42:
                assert '排中律' in recap, file
            if i == 22:
                assert 'ext x' in tactics, file
            if i == 29:
                assert '↑↑y' in intro and 'y.val.val' in intro, file
            if i in (22, 34):
                assert 'Set.univ' in guidance and '∈ univ' not in guidance, file
            if i in (13, 15):
                # The empty type and the zero case must remain visible. A chosen
                # element of the nonempty side belongs in the hidden example.
                j = next(k for k, t in enumerate(tactics) if 'Fin.elim0' in t)
                prompt = re.sub(r'Fin\s+0|第\d+問', '', prompts[j])
                assert not re.search(r'0|０|ゼロ', prompt), (file, 'element revealed')
            if i in (33, 45):
                visible = re.sub(r'第\d+[回問]', '', guidance)
                clue = r'\d|posOne|最小の|一番小さ' if i == 33 else r'0|０|ゼロ'
                assert not re.search(clue, visible), (file, 'visible counterexample')
            if i == 33:
                assert '∃' in goal and 'posOne' not in goal and '∉ TextII.positiveEvens' in goal, file
            if i == 34:
                assert any('TextII.existsNonEven' in t for t in tactics), file
            if i == 36:
                for token in ('TextII.dedekindInfinite', 'TextII.evensProper',
                              'Equiv.ofBijective', 'TextII.doubleToEvensBijective'):
                    assert any(token in t for t in tactics), (file, token)
        if name == 'CompositionQuotients':
            tactics = [t.strip() for _, _, t in groups]
            # Check through the prompt that asks for a choice, before revealing the example.
            choices = {9: ('rcases h ', r'\btrue\b|\bfalse\b'),
                       10: ('have heq', r'\btrue\b|\bfalse\b'),
                       20: ('refine ⟨', r'2\s*(?:[*×]\s*)?[{]?k|[k}]\s*[*×]\s*2'),
                       24: ('refine ⟨', r'[-−]\s*1'),
                       25: ('rcases hr', r'3\s*の倍数では|3\s*で割り切れ')}
            if i in choices:
                step, clue = choices[i]
                j = next(j for j, t in enumerate(tactics) if t.startswith(step))
                assert not re.search(clue, '\n'.join([title, intro, *prompts[:j+1]])), (file, 'witness revealed')
            if i == 14:
                assert '(hab : s.r a b)' in goal and goal.endswith('= f b := by'), file
                assert tactics == ['rw [TextII.descendOnRep]', 'exact h a b hab'], file
            if i in (16, 32):
                use = 'congrFun hH a' if i == 16 else 'congrArg Subtype.val hqr'
                assert use in tactics[-2] and 'fun ' not in tactics[-2], file
        if name == 'ImagesPreimages':
            tactics = [t.strip() for _, _, t in groups]
            if i in (5, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 33, 37):
                assert tactics[0] == ('ext y' if i in (13, 22, 37) else 'ext x'), file
            if i in (*range(7, 23), 33, 34, 35):
                assert '排中律' in recap, file
            if i in (13, 27, 29, 35):
                target, clue = {
                    13: ('refine ⟨-Real.sqrt', r'負の平方根|[-−]\s*(?:√|Real\.sqrt)'),
                    27: ('have hy', r'(?:元|値|出力)\s*1|1\s*を使'),
                    29: ('have hx', r'[-−]\s*1'),
                    35: ('have hx', r'\[0,\s*1\]|負の値|[-−]1\s*(?:を|は|が)')
                }[i]
                j = next(j for j, t in enumerate(tactics) if t.startswith(target))
                early = '\n'.join([title, intro, *prompts[:j+1]])
                assert not re.search(clue, early), (file, 'witness revealed')
            # New notation hides the definition name from the lexical checker.
            if "⁻¹'" in goal:
                assert 'Set.preimage' in active['Definition'], (file, 'preimage not unlocked')
        for branch in branches:
            assert {'have', 'rcases'} <= active['Tactic'], (file, branch)
            assert '(strict := true)' in groups[branch.step][0], (file, 'overlapping detour')
            flexible_pairs += check_pair(file, branch.hint, branch.hidden, branch.destruct)
            hints += 2
            branch_code = '\n'.join(branch.tactics(branch.name))
            assert '```lean\n' + branch_code + '\n```' in section, (file, chapter, 'detour')
            detours.add((number, i))
        for step_index, (hint, hidden, tactic) in enumerate(groups):
            if step_index not in sources:
                hints += 2
                flexible_pairs += check_pair(file, hint, hidden, tactic)
            if tactic.startswith('  have '):
                assert '(strict := true)' in groups[sources.get(step_index, step_index)][0], (file, tactic)
            assert 'Nat.rec' not in tactic, file
            if tactic.startswith('  change '):
                assert len(tactic.strip()) <= 64, (file, tactic)
            if name == 'UncountableSets':
                assert not re.search(r'\b(?:tsum\w*|Summable)\b|∑\'', tactic), (file, tactic)
            assert tactic.startswith('  ') and not tactic.startswith('  Hint'), (file,tactic)
            assert not re.search(r'\b(sorry|admit)\b', tactic), file
            first=tactic.strip().split()[0]
            if first == 'have':
                assert ':=' in tactic, (file, 'have requires := in a single-line proof', tactic)
            assert first in active['Tactic'], (file,first,'not yet unlocked')
            # Check tactic names inside term proofs too (e.g. ⟨1, rfl⟩).
            nested = re.findall(r'(?<![\w.])rfl(?![\w.])', tactic)
            nested += re.findall(r'\bby\s+([\w]+)', tactic)
            nested += re.findall(r'<;>\s*([\w]+)', tactic)
            for name2 in nested:
                assert name2 in active['Tactic'], (file, name2, 'nested tactic not yet unlocked')
            for lemma in registered['Theorem'].intersection(occurrences(tactic)):
                assert lemma in active['Theorem'], (file,lemma)
            for definition in registered['Definition'].intersection(occurrences(tactic)):
                if first=='unfold':
                    assert definition in active['Definition'], (file,definition)
            for definition in new_names['Definition'].intersection(occurrences(tactic)):
                assert definition in active['Definition'], (file, definition, 'new definition not yet unlocked')
            steps.append(tactic)

        assert all('·' not in step for step in steps), file
        expected.append('example '+goal+'\n'+'\n'.join(steps))
        assert '```lean\n' + expected[-1] + '\n```' in section, (file, chapter, 'proof')
    print(f'PASS: {name}: {len(files)} levels, {hints-before} hints')

# A copied introduction can be one line, even when the doc continues with a recap.
# Index long opening phrases to avoid comparing every pair of strings.
openings = {}
for passage in introductions:
    if len(passage) >= 12:
        openings.setdefault(passage[:12], []).append(passage)
copies = set()
same_statement = {}
# A name or a prose sentence in backticks is not a signature. Audit every world,
# including definitions and theorems shared across branches.
signature = re.compile(r'^`[^`\n]*[:=][^`\n]+`')
missing_formulas = {}
doc_count = 0
for folder in ('Topics', 'Doc'):
    for topic in sorted((root / 'Game' / folder).rglob('*.lean')):
        source = topic.read_text(encoding='utf-8')
        docs = re.findall(r'/--((?:(?!-/)[\s\S])*?)-/\s*(Definition|Theorem|Tactic)Doc\s+(\S+)', source)
        documented = [(kind, key) for _, kind, key in docs if kind != 'Tactic']
        declared = re.findall(r'^(Definition|Theorem)Doc\s+(\S+)', source, re.M)
        assert documented == declared, (topic, 'missing inventory description')
        for description, kind, key in docs:
            if kind != 'Tactic':
                doc_count += 1
                if not signature.match(description.strip()):
                    missing_formulas.setdefault(str(topic.relative_to(root / 'Game')), []).append(key)
            prose = re.sub(r'^`[^`\n]+`[ \t]*\n', '', description.strip())
            body = re.sub('^' + re.escape(key) + '[:：]', '', normalize_prose(prose))
            body = re.sub(r'^[^。]*で用いる(?:定理|定義)。', '', body)
            matches = {body, *(normalize_prose(line) for line in prose.splitlines())}
            for line in tuple(matches):
                matches.update(p for p in openings.get(line[:12], ()) if line.startswith(p))
            for passage in matches:
                for level, statement in introductions.get(passage, []):
                    declaration = '\ntheorem ' + key.removeprefix('TextII.') + ' ' + statement + '\n'
                    # A definition can repeat a notation note at the level that introduces it.
                    own_note = key in passage and any(
                        key in line.split()[1:] for line in level.read_text(encoding='utf-8').splitlines()
                        if line.startswith('NewDefinition '))
                    if (topic.stem != level.parent.name or topic.stem in ('ImagesPreimages', 'CompositionQuotients', 'FiniteInfinite', 'CardinalityBijections', 'CountableSets', 'UncountableSets', 'CantorTheorem', 'NaiveSetTheory', 'ZFCAxioms', 'ChoiceAxiom', 'NaturalConstruction', 'NumberConstruction', 'StructureIsomorphisms', 'BasicExercises', 'AdvancedExercises')
                            or (declaration not in source and not own_note)):
                        copies.add((topic.name, key, level.name))
                    else:
                        same_statement.setdefault(topic.stem, set()).add(key)
assert not copies, ('inventory description copied from a level introduction', sorted(copies))
for topic, keys in sorted(same_statement.items()):
    print(f'REVIEW: {topic}: same-topic wording matches: {len(keys)}.')
    if '--list-reuse' in sys.argv[1:]:
        print('  ' + ', '.join(sorted(keys)))
print('PASS: no inventory descriptions copied from unrelated level introductions.')
# --strict-formulas is now the default. Keep --list-missing-formulas for diagnostics.
if '--list-missing-formulas' in sys.argv[1:]:
    for path, keys in sorted(missing_formulas.items()):
        print(f'REVIEW: {path} ({len(keys)}): ' + ', '.join(keys))
assert not missing_formulas, ('missing first-line inventory formula (use --list-missing-formulas)',
                              {path: len(keys) for path, keys in missing_formulas.items()})
print(f'PASS: all {doc_count} definition/theorem docs start with a formula.')
print(f'PASS: {len(titles)} distinct titles and openings, {paper_exercises} paper exercises '
      f'with answers, {len(counts)} matching world recaps.')
assert {(20, 7), (20, 8), (21, 8), (29, 37)} <= detours
assert flexible_pairs, 'All hints are strict'
print(f'PASS: {flexible_pairs} flexible hint pairs and {len(detours)} levels with have/rcases detours.')
assert len(expected) == 996 and len(counts) == 29
solutions=(root/'Test/ModelSolutions.lean').read_text(encoding='utf-8')
actual=re.findall(r'^example .+?(?=\n\n|\Z)', solutions, re.S|re.M)
assert [x.strip() for x in actual]==[x.strip() for x in expected], 'ModelSolutions differs from level proofs'
assert 'import Game.Levels.Propositions' in (root/'Game.lean').read_text(encoding='utf-8')
assert 'MakeGame' in (root/'Game.lean').read_text(encoding='utf-8')
topics2 = (root/'Game/Topics/Connectives.lean').read_text(encoding='utf-8')
for i, lemma in [(7,'deMorganAnd'),(8,'deMorganOr')]:
    example = expected[16+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics2, lemma
topics3 = (root/'Game/Topics/Implications.lean').read_text(encoding='utf-8')
for i, lemma in [(3,'impAsOr'),(4,'negImp'),(5,'contraIff'),(7,'evenOfFour'),(13,'evenOfSquare')]:
    doc = re.search(r'/-- ([^/]+?) -/\nTheoremDoc TextII\.' + lemma + r' as ', topics3)
    assert doc and f'`TextII.{lemma} ' in doc[1] and ' : ' in doc[1], (lemma, 'inventory signature')
    example = expected[32+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics3, lemma
topics4 = (root/'Game/Topics/Quantifiers.lean').read_text(encoding='utf-8')
for i, lemma in [(12,'notBForall'),(13,'notBExists'),(19,'notAll'),(20,'notExists')]:
    doc = re.search(r'/-- ([^/]+?) -/\nTheoremDoc TextII\.' + lemma + r' as ', topics4)
    assert doc and f'`TextII.{lemma} ' in doc[1] and ' ↔ ' in doc[1], (lemma, 'inventory signature')
    assert any(op in doc[1] for op in ('rw [', 'simp only [', '.mp ')), (lemma, 'inventory usage')
    example = expected[49+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics4, lemma
topics5 = (root/'Game/Topics/Inference.lean').read_text(encoding='utf-8')
# The axiom comparison still uses the proof from 2.6, now distinct from 5.1.
em = expected[16+6-1]
assert em.split(' := by', 1)[0] != expected[74].split(' := by', 1)[0], '5.1 repeats 2.6'
em = em.replace('example ', 'theorem excludedMiddle ', 1)
assert em+'\n' in topics5, 'excludedMiddle'
for i, lemma in [(1, 'peirce'), (5, 'doubleNeg'), (9, 'modusPonens'), (13, 'modusTollens'), (17, 'decidableExcludedMiddle')]:
    example = expected[74+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics5, lemma
topics6 = (root/'Game/Topics/Sets.lean').read_text(encoding='utf-8')
for i, lemma in [(10, 'eqIffSubsetBoth'), (13, 'emptySubset')]:
    example = expected[95+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics6, lemma
docs6 = (root/'Game/Doc/Sets.lean').read_text(encoding='utf-8') + '\n' + topics6
for kind, name, parts in [
    ('Tactic', 'ext', ('`ext x`', '`x ∈ A ↔ x ∈ B`')),
    ('Tactic', 'subst', ('`h : x = a`', '`h : a = x`', '`subst x`')),
    ('Theorem', 'Set.mem_insert_iff', ('x ∈ insert a S ↔ x = a ∨ x ∈ S', 'rw [Set.mem_insert_iff] at hx')),
    ('Theorem', 'Set.mem_singleton_iff', ('a ∈ {b} ↔ a = b', 'rw [Set.mem_singleton_iff] at hx')),
    ('Theorem', 'or_assoc', ('((P ∨ Q) ∨ R) ↔ (P ∨ (Q ∨ R))', 'rw [or_assoc]')),
    ('Theorem', 'or_self', ('(P ∨ P) = P', 'simp only [or_self]')),
    ('Theorem', 'Set.Subset.antisymm', ('hAB : A ⊆ B', 'hBA : B ⊆ A', 'Set.Subset.antisymm hAB hBA : A = B')),
    ('Theorem', 'le_of_not_gt', ('¬ (b < a) → a ≤ b', 'le_of_not_gt h')),
    ('Theorem', 'mul_pos', ('0 < a * b', 'mul_pos ha hb')),
    ('Theorem', 'sub_pos', ('0 < a - b ↔ b < a', 'sub_pos.mpr h')),
    ('Theorem', 'False.elim', ('False.elim h : C', 'exact False.elim h')),
    ('Theorem', 'Set.empty_subset', ('Set.empty_subset A : ∅ ⊆ A', 'exact Set.empty_subset A')),
    ('Theorem', 'Set.ext', ('h : ∀ x, x ∈ A ↔ x ∈ B', 'apply Set.ext')),
    ('Theorem', 'TextII.eqIffSubsetBoth', ('A = B ↔ A ⊆ B ∧ B ⊆ A', '.mp h', '.mpr h')),
    ('Theorem', 'TextII.emptySubset', ('TextII.emptySubset A : ∅ ⊆ A', 'exact TextII.emptySubset TextII.mixedA')),
    ('Definition', 'Set.Ioo', ('Set.Ioo a b = {x | a < x ∧ x < b}', 'change -2 < x ∧ x < 2')),
    ('Definition', 'TextII.squareBelowFour', ('TextII.squareBelowFour = {x : ℝ | x ^ 2 < 4}', 'change x ^ 2 < 4')),
    ('Definition', 'TextII.Obj', ('TextII.Obj.num (n : ℤ)', 'TextII.Obj.single (x : TextII.Obj)', 'TextII.Obj.empty', 'cases h')),
    ('Definition', 'TextII.mixedC', ('TextII.mixedC = {TextII.Obj.num 1, TextII.Obj.single (TextII.Obj.num 1)}', 'unfold TextII.mixedC')),
    ('Definition', 'TextII.mixedA', ('TextII.mixedA = {TextII.Obj.num 1, TextII.Obj.num 2}', 'unfold TextII.mixedA')),
]:
    doc = re.search(r'/--((?:(?!-/)[\s\S])*?)-/\n'+kind+r'Doc '+re.escape(name)+r'(?= as |\n)', docs6)
    assert doc and all(part in doc[1] for part in parts), (name, 'inventory formula and usage')
supplement6 = (root/'Test/World06Supplement.lean').read_text(encoding='utf-8')
assert 'fail_if_success' in supplement6
assert 'attribute [pp_nodot] TextII.Obj.single' in topics6, 'Obj.single display'
single_note = '`(TextII.Obj.num 1).single.single` は `TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1))` と同じ符号'
assert single_note in topics6, 'Obj inventory notation'
assert single_note in (root/'Game/Levels/Sets/L16_MixedNumber.lean').read_text(encoding='utf-8'), 'Obj introduction notation'
assert single_note in (root/'docs/world06.md').read_text(encoding='utf-8'), 'Obj world guide notation'
assert '#guard_msgs (whitespace := lax) in' in supplement6 and 'trace: ⊢ TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1))' in supplement6, 'Obj display regression'
topics7 = (root/'Game/Topics/SetOperations.lean').read_text(encoding='utf-8')
for i, lemma in [(12,'relativeDeMorganUnion'), (13,'relativeDeMorganInter'), (15,'interDistribUnion'), (16,'unionDistribInter'), (18,'symDiffEmptyIff')]:
    example = expected[119+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics7, lemma
# Ensure no new tactic is first unlocked in World 07. Explicit world order is acyclic;
# this lexical check is not GameServer's elaborated dependency analysis.
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/SetOperations').glob('L*.lean'))
# World 7: nonduplicated exercises, constructive proof style, and informative inventory.
levels7 = sorted((root/'Game/Levels/SetOperations').glob('L*.lean'))
texts7 = [p.read_text(encoding='utf-8') for p in levels7]
assert not any('open scoped Classical' in src for src in texts7)
assert not re.search(r'^  classical\b', topics7, re.M)
assert not re.search(r'\bfun\b|(?<!False)\.elim\b', expected[119+18-1]), '7.18 uses familiar rcases'
assert 'rcases hx with ⟨ha, hna⟩ | hright' in expected[119+18-1]
assert r'(A \ B) \ C = A \ (B ∪ C)' in expected[119+19-1] and 'rw [TextII.deMorganOr' in expected[119+19-1]
assert r'U \ (A ∩ (B ∪ C)) = (U \ A) ∪ ((U \ B) ∩ (U \ C))' in expected[119+20-1]
assert 'rw [TextII.relativeDeMorganInter U A (B ∪ C)]' in expected[119+20-1]
assert 'rw [TextII.relativeDeMorganUnion U B C]' in expected[119+20-1]
for src in (topics7, (root/'Game/Doc/Support.lean').read_text(encoding='utf-8')):
    names = re.findall(r'^(?:Theorem|Definition)Doc (\S+) as ', src, re.M)
    for item in names:
        doc = re.search(r'/--((?:(?!-/)[\s\S])*?)-/\n(?:Theorem|Definition)Doc '+re.escape(item)+r' as ', src)
        assert doc and re.search(r'`[^\n`]+(?:=|↔|≤|<|∈|≠|Finite)[^\n`]*`', doc[1]) and len(doc[1].strip()) > 50, (item, 'world 7 / support inventory')
# Release the proved World 7 lemmas at the next level, not in a final batch.
for number, name in [(13,'relativeDeMorganUnion'),(14,'relativeDeMorganInter'),(16,'interDistribUnion'),(17,'unionDistribInter'),(19,'symDiffEmptyIff')]:
    holders = [i for i, src in enumerate(texts7, 1) if re.search(r'^NewTheorem .*\bTextII\.'+name+r'\b', src, re.M)]
    assert holders == [number], (name, holders)
assert r'`U \\ A ∩ (U \\ B)`' in texts7[11] and '同じ優先順位で左から結合' in texts7[11]
topics8 = (root/'Game/Topics/SetFamilies.lean').read_text(encoding='utf-8')
levels8 = sorted((root/'Game/Levels/SetFamilies').glob('L*.lean'))
texts8 = [p.read_text(encoding='utf-8') for p in levels8]
assert '↑↑n' in texts8[14] and '↑↑n' in texts8[15] and '↑↑n' in topics8
assert r'`fun i => U \\ A i`' in texts8[22] and '束縛変数' in texts8[22]
assert r'`(fun i => U \\ A i) i`' in texts8[22] and r'`U \\ A i` と同じ意味' in texts8[22]
for i in (20, 22, 24):
    proof = expected[139+i-1].split(' := by\n',1)[1]
    assert not re.search(r'\bfun\b', proof), (i, 'world 8 proof uses tactics')
assert 'have h1 := hall ⟨1, Nat.zero_lt_succ 0⟩' in expected[139+20-1]
assert 'rw [TextII.notAll]\n  rfl' in expected[139+22-1]
assert 'by_contra hne' in expected[139+24-1] and 'by_contra hi' in expected[139+24-1]
assert all('第4ワールド' not in src and '第一式' not in src and '第二式' not in src for src in [topics8,*texts8])
for item in re.findall(r'^(?:Theorem|Definition)Doc (\S+) as ', topics8, re.M):
    doc = re.search(r'/--((?:(?!-/)[\s\S])*?)-/\n(?:Theorem|Definition)Doc '+re.escape(item)+r' as ', topics8)
    assert doc and re.search(r'`[^\n`]+(?:=|↔|≤|<|∈|≠|False)[^\n`]*`', doc[1]) and len(doc[1].strip()) > 50, (item, 'world 8 inventory')

for i, lemma in [(15,'existsPositiveIndexGt'),(16,'indexCastPos'),(17,'radiusPos'),(18,'existsRadiusLt'),(19,'centeredOpenInter'),(20,'positiveOpenInter'),(21,'complIUnion'),(22,'complIInter'),(23,'relativeComplUnion'),(24,'relativeComplInter')]:
    example = expected[139+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics8, lemma
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/SetFamilies').glob('L*.lean'))
supplement8 = (root/'Test/World08Supplement.lean').read_text(encoding='utf-8')
assert 'hn : 1 / r < ↑↑n' in supplement8 and 'hnpos : 0 < ↑↑n' in supplement8
assert supplement8.count('#guard_msgs') >= 7 and 'Set.Ioc' in supplement8

topics9 = (root/'Game/Topics/PowersetsProducts.lean').read_text(encoding='utf-8')
for i, lemma in [(10,'powersetCard'), (12,'pairEqIff')]:
    example = expected[166+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics9, lemma
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/PowersetsProducts').glob('L*.lean'))
assert len(list((root/'Game/Levels/PowersetsProducts').glob('L*.lean'))) == 29
levels9 = sorted((root/'Game/Levels/PowersetsProducts').glob('L*.lean'))
texts9 = [p.read_text(encoding='utf-8') for p in levels9]
for i, src9 in enumerate(texts9, 1):
    disabled = re.findall(r'^DisabledTactic (.+)$', src9, re.M)
    assert disabled == (['decide'] if i in (21, 24) else []), (i, 'world 9 tactic restrictions')
proofs9 = [example.split(' := by\n',1)[1] for example in expected[166:195]]
for i in (7, 8, 9, 21, 22, 24, 25, 26, 27, 28):
    assert len(proofs9[i-1].splitlines()) >= 2 and 'decide' not in proofs9[i-1], (i, 'reason about the sets')
assert proofs9[4].startswith('  ext B\n') and proofs9[28].startswith('  ext p\n')
assert 'congrArg Prod.fst' in proofs9[11] and 'congrArg Prod.snd' in proofs9[11]
assert 'apply Prod.ext' in proofs9[11]
assert '𝒫 A' in texts9[0]
for i in (22, 26, 28):
    assert 'hA : A.card = 3' in texts9[i-1], (i, 'use general finite sets')
    assert 'rw [TextII.powersetCard' in proofs9[i-1] or 'rw [Finset.card_product]' in proofs9[i-1]
for i in (20, 24, 25, 26, 28):
    assert '×ˢ' in texts9[i-1].split('\nStatement ')[1].split(' := by')[0]
assert '.trans' not in proofs9[25]
assert 'Subtype.ext' not in texts9[11].split('NewTheorem ')[1].splitlines()[0]
assert 'NewTheorem Subtype.ext «trans»' in texts9[28]
for item in re.findall(r'^(?:Theorem|Definition)Doc (\S+) as ', topics9, re.M):
    doc = re.search(r'/--((?:(?!-/)[\s\S])*?)-/\n(?:Theorem|Definition)Doc '+re.escape(item)+r' as ', topics9)
    assert doc and '`' in doc[1] and len(doc[1].strip()) > 50, (item, 'world 9 inventory')
supplement9 = (root/'Test/World09Supplement.lean').read_text(encoding='utf-8')
assert supplement9.count('fail_if_success decide') == 3 and '𝒫 A' in supplement9

topics10 = (root/'Game/Topics/Relations.lean').read_text(encoding='utf-8')
for i, lemma in [(18, 'dvdRelRefl'), (19, 'dvdRelTrans'), (20, 'dvdRelNotSymm'), (21, 'dvdRelNotAntisymm'), (23, 'evenDiffRefl'), (24, 'evenDiffSymm'), (25, 'evenDiffNotAntisymm'), (26, 'evenDiffTrans')]:
    example = expected[195+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics10, lemma
assert len(list((root/'Game/Levels/Relations').glob('L*.lean'))) == 29
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/Relations').glob('L*.lean'))
entries10 = re.findall(r'/-- ((?:(?!-/)[\s\S])*?) -/\n(?:Theorem|Definition)Doc (\S+) as ', topics10)
assert len(entries10) == 26
for doc, item in entries10:
    formulas = re.findall(r'`([^`]+)`', doc)
    assert len(formulas) >= 2 and item in formulas[0], (item, 'world 10 formula and usage')
    assert any(op in formulas[0] for op in (' = ', ' ↔ ', ' : ')), (item, 'world 10 formula')
topics11 = (root/'Game/Topics/EquivalenceRelations.lean').read_text(encoding='utf-8')
for i, lemma in [(4, 'modRelRefl'), (5, 'modRelSymm'), (6, 'modRelTrans'), (7, 'modRelEquiv'), (10, 'classEqOfCommon'), (11, 'classEqIff'), (13, 'classNonempty'), (14, 'classOverlap'), (15, 'classCover'), (16, 'classesPartition'), (17, 'sameBlockRefl'), (18, 'sameBlockSymm'), (19, 'sameBlockTrans'), (20, 'partitionEquiv'), (21, 'relationRoundTrip'), (22, 'blockClassEq'), (23, 'partitionRoundTrip'), (26, 'class4Description'), (27, 'mod4Remainder'), (28, 'mod4RemainderCases'), (29, 'mod4Four'), (30, 'mod4Distinct'), (31, 'mod4Classes'), (32, 'blockRelIff'), (33, 'blockPairs')]:
    example = expected[224+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics11, lemma
assert len(list((root/'Game/Levels/EquivalenceRelations').glob('L*.lean'))) == 33
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/EquivalenceRelations').glob('L*.lean'))
topics12 = (root/'Game/Topics/OrderRelations.lean').read_text(encoding='utf-8')
for topic, number, count in [(topics11, 11, 44), (topics12, 12, 64)]:
    entries = re.findall(r'/-- ((?:(?!-/)[\s\S])*?) -/\n(?:Theorem|Definition)Doc (\S+) as ', topic)
    assert len(entries) == count, (number, 'inventory size')
    for doc, item in entries:
        formulas = re.findall(r'`([^`]+)`', doc)
        assert len(formulas) >= 2 and item in formulas[0], (item, 'formula and usage')
        assert any(op in doc for op in (' = ', ' ↔ ', ' : ', '∀ ')), (item, 'formula')
for i, lemma in [(1, 'subsetPartial'), (2, 'dvdOrderRefl'), (3, 'dvdOrderAnti'), (4, 'dvdOrderTrans'), (5, 'dvdPartial'), (7, 'greatestUnique'), (8, 'leastUnique'), (9, 'greatestMaximal'), (10, 'leastMinimal'), (11, 'maximalGreatest'), (12, 'omitProper'), (13, 'omitMaximal'), (15, 'omitTwoNotSubset'), (17, 'noUpperOmissions'), (18, 'noGreatestProper'), (19, 'supUnique'), (20, 'infUnique'), (21, 'greatestSup'), (22, 'supMemGreatest'), (23, 'leastInf'), (25, 'singletonUpperIff'), (26, 'singletonSup'), (27, 'singletonLowerIff'), (28, 'singletonInf'), (29, 'intervalWitness'), (30, 'openSup'), (31, 'reflectInterval'), (32, 'openInf'), (33, 'powersetGreatest'), (34, 'powersetLeast'), (35, 'singletonSubset'), (36, 'powersetTwoNotTotal'), (37, 'dvd12Iff'), (38, 'upper46Iff'), (39, 'sup46'), (40, 'p12NotMem')]:
    example = expected[257+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics12, lemma
assert len(list((root/'Game/Levels/OrderRelations').glob('L*.lean'))) == 41
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/OrderRelations').glob('L*.lean'))
assert not re.search(r'(?<![\w.])(?:Reflexive|Symmetric|Transitive)\s+\(', topics12), 'unqualified relation predicate'
topics13 = (root/'Game/Topics/Maps.lean').read_text(encoding='utf-8')
topics14 = (root/'Game/Topics/Bijections.lean').read_text(encoding='utf-8')
topics15 = (root/'Game/Topics/ImagesPreimages.lean').read_text(encoding='utf-8')
topics16 = (root/'Game/Topics/CompositionQuotients.lean').read_text(encoding='utf-8')
topics17 = (root/'Game/Topics/FiniteInfinite.lean').read_text(encoding='utf-8')
topics18 = (root/'Game/Topics/CardinalityBijections.lean').read_text(encoding='utf-8')
topics19 = (root/'Game/Topics/CountableSets.lean').read_text(encoding='utf-8')
topics20 = (root/'Game/Topics/UncountableSets.lean').read_text(encoding='utf-8')
topics21 = (root/'Game/Topics/CantorTheorem.lean').read_text(encoding='utf-8')
topics22 = (root/'Game/Topics/NaiveSetTheory.lean').read_text(encoding='utf-8')
topics23 = (root/'Game/Topics/ZFCAxioms.lean').read_text(encoding='utf-8')
topics24 = (root/'Game/Topics/ChoiceAxiom.lean').read_text(encoding='utf-8')
topics25 = (root/'Game/Topics/NaturalConstruction.lean').read_text(encoding='utf-8')
topics26 = (root/'Game/Topics/NumberConstruction.lean').read_text(encoding='utf-8')
topics27 = (root/'Game/Topics/StructureIsomorphisms.lean').read_text(encoding='utf-8')
topics28 = (root/'Game/Topics/BasicExercises.lean').read_text(encoding='utf-8')
topics29 = (root/'Game/Topics/AdvancedExercises.lean').read_text(encoding='utf-8')
for topic, count in [(topics13, 34), (topics14, 43), (topics15, 35), (topics16, 36), (topics17, 50), (topics18, 70), (topics19, 79), (topics20, 80), (topics21, 32), (topics22, 27), (topics23, 43), (topics24, 59), (topics25, 55), (topics26, 116), (topics27, 53), (topics28, 46), (topics29, 53)]:
    entries = re.findall(r'/--((?:(?!-/)[\s\S])*?)-/\n(?:Definition|Theorem)Doc (\S+) as ', topic)
    assert len(entries) == len({key for _, key in entries}) == count
    for description, key in entries:
        formula = re.match(r'`(\S+) [^`\n]+`\n\n(.+)', description.strip())
        # Value projections in world 17 start with (TextII.doublePos n).val, etc.
        head = {'TextII.doublePos': '(TextII.doublePos', 'TextII.doubleToEvens': '(TextII.doubleToEvens',
                'TextII.posOne': 'TextII.posOne.val'}.get(key, key)
        assert formula and formula[1] == head, (key, 'wrong inventory formula')
        assert '`' in formula[2] and 'で用いる定理' not in description, key
assert '`funext x`' in topics13 and '`x ∈ S ↔ x ∈ T`' in topics13
for i, lemma in [(4, 'graphUnique'), (6, 'finiteMapCard'), (13, 'squareRange'), (20, 'rangeRestrict'), (25, 'mapCompAssoc'), (26, 'mapIdComp'), (27, 'mapCompId'), (28, 'shiftedRange'), (29, 'shiftedRestrictedRange'), (30, 'shiftedCollision'), (31, 'restrictedNoCollision'), (32, 'addAfterDouble'), (33, 'doubleAfterAdd'), (34, 'differentCompositions')]:
    example = expected[298+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics13, lemma
assert len(list((root/'Game/Levels/Maps').glob('L*.lean'))) == 34
assert not any(re.search(r'(?<![\w.])funext(?![\w.])', line) for name in worlds[:worlds.index('Maps')] for p in (root/'Game/Levels'/name).glob('L*.lean') for line in p.read_text(encoding='utf-8').splitlines() if line.startswith('  ') and not line.startswith('  Hint ')), 'funext used before World 13'
for i, lemma in [(2, 'affineInjective'), (4, 'affineSurjective'), (5, 'surjIffRangeUniv'), (6, 'squareEqualValues'), (7, 'squareNotInjective'), (8, 'squareNotSurjective'), (9, 'affineBijective'), (10, 'bijectiveIffUnique'), (11, 'affineLeft'), (12, 'affineRight'), (14, 'inverseRight'), (15, 'inverseLeft'), (16, 'injectiveOfLeft'), (17, 'surjectiveOfRight'), (18, 'leftFromComp'), (19, 'rightFromComp'), (20, 'bijectiveIffInverse'), (21, 'inverseUnique'), (22, 'oneToTwoLeft'), (23, 'oneToTwoNotRight'), (24, 'doubleIntInjective'), (25, 'doubleIntNotSurjective'), (26, 'nonnegCodomainEqual'), (27, 'squareToNonnegNotInjective'), (28, 'squareToNonnegSurjective'), (29, 'squareOnNonnegInjective'), (30, 'squareOnNonnegSurjective'), (31, 'squareOnNonnegBijective')]:
    example = expected[332+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics14, lemma
assert len(list((root/'Game/Levels/Bijections').glob('L*.lean'))) == 32
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/Bijections').glob('L*.lean'))
for lemma in ('sqLeLower', 'sqLeUpper', 'sqLeBound', 'boundLeSq'):
    prefix = '0 ≤ r → ' + ('x ^ 2 ≤ r ^ 2 → ' if lemma in ('sqLeLower', 'sqLeUpper') else '(')
    assert f'`TextII.{lemma} x r : {prefix}' in topics15, (lemma, 'missing hypotheses')
for i, lemma in [(2, 'imageIntro'), (5, 'preimageEqInverseImage'), (6, 'imageSubsetIff'), (7, 'sqLeLower'), (8, 'sqLeUpper'), (9, 'sqLeBound'), (10, 'boundLeSq'), (11, 'squareImageSubset'), (12, 'squarePreimageRay'), (13, 'squareImageInterval'), (14, 'squareImageExample'), (15, 'squarePreimageExample'), (18, 'preimageUnion'), (19, 'preimageInter'), (20, 'preimageCompl'), (21, 'preimageDiff'), (22, 'imageUnion'), (23, 'imageInterSubset'), (24, 'imageInterOfInjective'), (25, 'squareImageMinusOne'), (26, 'squareImageOne'), (27, 'imageInterCounterexample'), (28, 'subsetPreimageImage'), (29, 'preimageImageCounterexample'), (30, 'preimageImageOfInjective'), (31, 'injectiveOfPreimageImage'), (32, 'imagePreimageSubset'), (33, 'squarePreimageUnit'), (34, 'squareImageUnit'), (35, 'imagePreimageCounterexample'), (36, 'imagePreimageOfSurjective'), (37, 'imagePreimageEqInterRange')]:
    example = expected[364+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics15, lemma
assert len(list((root/'Game/Levels/ImagesPreimages').glob('L*.lean'))) == 38
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/ImagesPreimages').glob('L*.lean'))
assert 'import Mathlib\n' not in topics15
# World 15: keep symbolic squares intact when specializing the radius to one.
for level_file, var, lemma in [('L15_SquarePreimageExample.lean', 'lower', 'boundLeSq'), ('L33_SquarePreimageUnit.lean', 'hb', 'sqLeBound')]:
    code = (root/'Game/Levels/ImagesPreimages'/level_file).read_text(encoding='utf-8')
    assert f'have {var} := TextII.{lemma} x 1 ' in code, (level_file, lemma)
    assert f'rw [hone] at {var}' in code, (level_file, 'keep x squared')
    assert f'  norm_num at {var}\n' not in code, (level_file, 'avoid broad norm_num on symbolic square equivalence')
for i, lemma in [(2, 'compInjective'), (3, 'compSurjective'), (4, 'compBijective'), (5, 'injectiveOfComp'), (6, 'surjectiveOfComp'), (7, 'compBijectiveParts'), (8, 'middleCompBijective'), (9, 'oneToTwoNotSurjective'), (10, 'twoToOneNotInjective'), (12, 'projectionSurjective'), (15, 'factorExist'), (16, 'factorUniqueness'), (17, 'factorUnique'), (18, 'descendSurjective'), (20, 'mod4To2Rel'), (21, 'mod4To2Respect'), (23, 'mod4To2Surjective'), (24, 'q4ZeroEqFour'), (25, 'q3ZeroNeFour'), (26, 'noMod4To3'), (27, 'projectionInjectiveIff'), (30, 'toRangeRespect'), (32, 'quotientToRangeInjective'), (33, 'quotientToRangeSurjective'), (34, 'quotientToRangeBijective')]:
    example = expected[402+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics16, lemma
assert len(list((root/'Game/Levels/CompositionQuotients').glob('L*.lean'))) == 34
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/CompositionQuotients').glob('L*.lean'))
assert 'import Mathlib' not in topics16
assert 'TextII.descend s f h (TextII.projection s a) = f a := by\n  rfl' in topics16
assert 'TextII.compInjective f g : Function.Injective f → Function.Injective g →' in topics16
assert 'TextII.mod4To2Rel a b : TextII.modRel 4 a b → TextII.modRel 2 a b' in topics16
assert not re.search(r'\bexercise16_\d+', topics16)
for i, lemma in [(6, 'removeForward'), (7, 'removeBackward'), (13, 'finSizeZero'), (14, 'finSizeSuccSucc'), (15, 'finSizeStep'), (16, 'finEquivSize'), (17, 'numberingUnique'), (19, 'inclusionInjective'), (20, 'subsetFinite'), (21, 'subsetCardLe'), (22, 'inclusionNotSurj'), (23, 'subsetCardLt'), (24, 'finSubsetNumbering'), (25, 'toRangeSurjective'), (26, 'rangeFinite'), (27, 'noEquivProper'), (30, 'doubleEvensInjective'), (31, 'doubleEvensSurjective'), (32, 'doubleToEvensBijective'), (33, 'existsNonEven'), (34, 'evensProper'), (35, 'dedekindInfinite'), (36, 'posNatInfinite'), (38, 'triplePairCards'), (39, 'triplePairNoEquiv'), (40, 'toRangeInjective'), (41, 'toRangeEquiv'), (42, 'finiteSelfSurjective'), (44, 'succInjective'), (45, 'succNotSurjective')]:
    example = expected[436+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics17, lemma
assert len(list((root/'Game/Levels/FiniteInfinite').glob('L*.lean'))) == 45
assert '`TextII.noEquivProper S : S ≠ Set.univ → ¬ Nonempty (α ≃ S)`' in topics17
assert '`TextII.dedekindInfinite S : S ≠ Set.univ → (α ≃ S) → Infinite α`' in topics17
supp17 = (root/'Test/World17Supplement.lean').read_text(encoding='utf-8')
for lemma in ('finEquivSize', 'dedekindInfinite', 'posNatInfinite', 'finiteSelfSurjective'):
    assert f'#print axioms TextII.{lemma}' in supp17, lemma
assert not re.search(r'^import Mathlib$', topics17, re.M)
for t in ('letI', 'infer_instance'):
    for name in worlds[:worlds.index('FiniteInfinite')]:
        for p in (root/'Game/Levels'/name).glob('L*.lean'):
            assert not re.search(r'^  '+t+r'\b', p.read_text(encoding='utf-8'), re.M), (p,t)
for i, lemma in [(2, 'sameSizeIffBijective'), (3, 'sameSizeRefl'), (4, 'sameSizeSymm'), (5, 'sameSizeTrans'), (6, 'cardEqToSize'), (7, 'sameSizeIffCardEq'), (8, 'sizeLEOfInj'), (12, 'sbStarMem'), (13, 'sbStarClosed'), (14, 'sbOutsideRange'), (15, 'sbInside'), (16, 'sbOutside'), (17, 'sbBothInside'), (18, 'sbBothOutside'), (19, 'sbMixed'), (20, 'sbInjective'), (21, 'sbStepBackSucc'), (22, 'sbStepBack'), (23, 'sbSurjInside'), (24, 'sbSurjOutside'), (25, 'sbSurjective'), (26, 'schroederBernstein'), (27, 'succStageZero'), (28, 'succStageStep'), (29, 'succStageExample'), (30, 'succStarEven'), (31, 'succOddOutside'), (32, 'succPairSwap'), (33, 'halfToClosedInj'), (34, 'closedHalfBounds'), (35, 'closedToHalfInj'), (36, 'intervalSameSize'), (37, 'sizeLERefl'), (38, 'sizeLETrans'), (39, 'sizeLEAntisymm'), (40, 'sameSizeToLE'), (41, 'sizeIffMutual'), (42, 'finIncludeInj'), (43, 'cardLEToSize'), (44, 'sizeLEIffCardLE'), (45, 'sizeLTIffCardLT'), (46, 'posToIntInj'), (47, 'intCodePos'), (48, 'intCodeInj'), (49, 'intCodeCast'), (50, 'intCodeNatPos'), (51, 'intToPosCast'), (52, 'intToPosInj'), (53, 'posNatSameSizeInt')]:
    example = expected[481+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics18, lemma
assert len(list((root/'Game/Levels/CardinalityBijections').glob('L*.lean'))) == 53
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/CardinalityBijections').glob('L*.lean'))
assert 'import Mathlib' not in topics18
assert 'Function.Embedding.schroeder_bernstein' not in topics18
# World 18: let the output equality determine the projection domain before applying ext.
for level_file, projection in [('L33_HalfToClosed.lean', 'Subtype.val'), ('L42_FinInclude.lean', 'Fin.val')]:
    code = (root/'Game/Levels/CardinalityBijections'/level_file).read_text(encoding='utf-8')
    assert f'  have heq := congrArg {projection} hab\n' in code, (level_file, 'infer output type')
assert 'TextII.schroederBernstein f g : Function.Injective f → Function.Injective g → ∃ h' in topics18
assert 'TextII.SizeLT α β = (TextII.SizeLE α β ∧ ¬ TextII.SameSize α β)' in topics18
assert 'TextII.sbMap f g a = if ha : a ∈ TextII.sbStar f g' in topics18
assert 'exercise18_' not in topics18 and '後者写像' not in topics18
supp18 = (root/'Test/World18Supplement.lean').read_text(encoding='utf-8')
for lemma in ('Equiv.ofBijective', 'Fintype.equivFin', 'TextII.sbMap', 'TextII.schroederBernstein',
              'TextII.posNatSameSizeInt', 'direct'):
    assert f'#print axioms {lemma}' in supp18, lemma

for i, lemma in [(3, 'countableOfInj'), (4, 'subsetCountable'), (6, 'countablyInfiniteOfCountable'), (7, 'countablyInfiniteCountable'), (8, 'countableIffFiniteOrCountablyInfinite'), (9, 'intRankNonneg'), (11, 'intRankCast'), (12, 'intRankZInj'), (13, 'intRankInj'), (14, 'intRankEven'), (15, 'intRankOdd'), (16, 'intRankSurj'), (17, 'integersCountablyInfinite'), (19, 'triTwiceStep'), (20, 'triTwice'), (21, 'triMono'), (23, 'diagSeparated'), (24, 'diagSame'), (25, 'diagInj'), (26, 'diagNextRow'), (27, 'diagNextWithin'), (28, 'diagSurjStep'), (29, 'diagSurj'), (30, 'pairsCountablyInfinite'), (31, 'firstIndexSpec'), (32, 'firstIndexMin'), (33, 'firstIndexInj'), (34, 'countableFromEnumeration'), (35, 'countableRange'), (36, 'countableIffEnumeration'), (38, 'posRatCast'), (39, 'posRatNumPos'), (40, 'posFractionSurj'), (41, 'positiveRationalsCountable'), (42, 'fractionSurj'), (43, 'rationalsCountable'), (44, 'natRatInj'), (45, 'rationalsCountablyInfinite'), (47, 'countableUnion'), (48, 'unionMapSurj'), (49, 'block3Inj'), (50, 'block3Surj'), (51, 'block3CountablyInfinite'), (52, 'denominatorRowCountable'), (53, 'denominatorUnion'), (54, 'rationalsByDenominator'), (55, 'commonEnumerationSurj')]:
    example = expected[534+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics19, lemma
assert len(list((root/'Game/Levels/CountableSets').glob('L*.lean'))) == 56
assert not re.search(r'^import Mathlib$', topics19, re.M)
assert not re.search(r'各段階で仮定とゴール|exercise19_', topics19)
supplement19 = (root/'Test/World19Supplement.lean').read_text(encoding='utf-8')
for lemma in ('TextII.firstIndex', 'TextII.countableUnion', 'TextII.rationalsByDenominator',
              'TextII.commonEnumerationSurj', 'unrank_rank', 'directSurj'):
    assert f'#print axioms {lemma}\n' in supplement19, lemma
# World 19: expose the cast equality before exact_mod_cast in L44.
l44, = (root/'Game/Levels/CountableSets').glob('L44_*.lean')
code = l44.read_text(encoding='utf-8')
assert '  change (a : ℚ) = (b : ℚ) at h\n' in code, (l44, 'expose the cast equality before exact_mod_cast')
for i, lemma in [(3, 'bitsNonempty'), (4, 'flipNe'), (5, 'diagonalEntryNe'), (6, 'diagonalNe'), (7, 'noSurjBitSeq'), (8, 'bitSeqNotCountable'), (9, 'notCountableOfInj'), (10, 'digitBounds'), (11, 'geoSummable'), (12, 'weightSummable'), (13, 'weightNonneg'), (14, 'termNonneg'), (15, 'termLe'), (16, 'termSummable'), (17, 'weightSum'), (18, 'ternaryBounds'), (20, 'termShift'), (21, 'tailSum'), (22, 'headTail'), (23, 'headZeroUpper'), (24, 'headOneLower'), (25, 'headMixed'), (26, 'headEq'), (27, 'tailEq'), (28, 'digitEqStep'), (29, 'digitEq'), (30, 'ternaryInj'), (31, 'realsNotCountable'), (32, 'intervalInj'), (33, 'intervalNotCountable'), (34, 'natRealInj'), (35, 'natRealStrict'), (36, 'rationalRealsCountable'), (37, 'rationalIrrationalUnion'), (38, 'irrationalRealsNotCountable'), (40, 'bitsRoundTrip'), (41, 'setRoundTrip'), (43, 'diagonalSet')]:
    example = expected[590+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics20, lemma
assert len(list((root/'Game/Levels/UncountableSets').glob('L*.lean'))) == 44
assert not re.search(r'^import Mathlib$', topics20, re.M)
assert 'Real.uncountable' not in topics20
assert not re.search(r'exercise20_|三進符号|任意演習', topics20)
supplement20 = (root/'Test/World20Supplement.lean').read_text(encoding='utf-8')
for lemma in ('noSurjBitSeq', 'countableIffEnumeration', 'bitSeqNotCountable',
              'rationalIrrationalUnion', 'setToBits', 'bitsSetEquiv', 'diagonalSet'):
    assert f'#print axioms TextII.{lemma}\n' in supplement20, lemma
for i, lemma in [(3, 'cantorMemDiagonal'), (4, 'cantorNegOfIff'), (5, 'cantorNotIffNot'), (6, 'cantorDiagonalNe'), (7, 'cantorMissingRange'), (8, 'cantorNoSurj'), (9, 'cantorSingletonMem'), (10, 'cantorSingletonInj'), (11, 'cantorSizeLE'), (12, 'cantorNoEquiv'), (13, 'cantorStrict'), (15, 'cantorEmptyPowerUnique'), (17, 'cantorThreeDiagonal'), (21, 'cantorNoGreatestSize'), (24, 'cantorTwoCard'), (25, 'cantorTwoPowerCard'), (26, 'cantorBoolNoEquivByCard'), (27, 'cantorBoolDiagonal'), (28, 'cantorBoolDiagonalNeBoth'), (29, 'cantorDecodeOutside'), (30, 'cantorDecodeEncode'), (31, 'cantorDecodeSurj'), (32, 'cantorNoReverseInj'), (33, 'cantorNoReverseEmbedding')]:
    example = expected[634+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics21, lemma
assert len(list((root/'Game/Levels/CantorTheorem').glob('L*.lean'))) == 33
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/CantorTheorem').glob('L*.lean'))
assert not re.search(r'^import Mathlib$', topics21, re.M)
assert 'Function.cantor_surjective' not in topics21 and 'Function.cantor_injective' not in topics21
assert 'cantorExercise' not in topics21 and '`TextII.cantorDiagonal f = {a | a ∉ f a}`' in topics21
assert '`TextII.cantorDecode i x = if h : ∃ S, i S = x then Classical.choose h else ∅`' in topics21
supplement21 = (root/'Test/World21Supplement.lean').read_text(encoding='utf-8')
for lemma in ('TextII.cantorNoSurj', 'TextII.cantorDecode', 'TextII.cantorNoReverseInj',
              'World21.directNoInj', 'World21.directNoEmbedding'):
    assert f'#print axioms {lemma}\n' in supplement21, lemma
levels22 = sorted((root/'Game/Levels/NaiveSetTheory').glob('L*.lean'))
for i, lemma in [(1, 'memRestrictSet'), (2, 'restrictSetSubset'), (10, 'russellSelf'), (11, 'russellContradiction'), (12, 'noRussellObject'), (13, 'unrestrictedGivesRussell'), (14, 'unrestrictedImpossible'), (15, 'unrestrictedGivesUniversal'), (16, 'boundedRussellMem'), (17, 'boundedRussellSubset'), (18, 'boundedRussellNoSelf'), (19, 'boundedRussellIff'), (20, 'boundedRussellNotMem'), (21, 'boundedRussellBoth'), (23, 'toyNoSelf'), (24, 'toyBounded'), (26, 'noUniversalGivenBounded'), (27, 'russellDirect')]:
    example = expected[667+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics22, lemma
    # The student can read the entry while proving it, but cannot cite it yet.
    lesson = levels22[i-1].read_text(encoding='utf-8')
    assert re.findall(r'^NewTheorem (.+)$', lesson, re.M) == ['TextII.' + lemma], (i, 'unlock')
    disabled = {'TextII.' + lemma}
    if i == 27:
        disabled.update('TextII.' + k for k in ('russellSelf', 'russellContradiction',
                                                 'noRussellObject', 'cantorNotIffNot'))
    rows = re.findall(r'^DisabledTheorem (.+)$', lesson, re.M)
    assert len(rows) == 1 and set(rows[0].split()) == disabled, (i, 'direct proof restrictions')
    assert not disabled.intersection(occurrences(example)), (i, 'proof uses disabled theorem')
supplement22 = (root/'Test/World22Supplement.lean').read_text(encoding='utf-8')
for lemma in ('TextII.russellContradiction', 'TextII.boundedRussellNotMem', 'TextII.noUniversalGivenBounded',
              'noVillageBarber', 'pairBounded', 'noSurjViaSeparation', 'noInjViaSeparation', 'russellDirectNested'):
    assert f'#print axioms {lemma}\n' in supplement22, lemma
assert len(list((root/'Game/Levels/NaiveSetTheory').glob('L*.lean'))) == 27
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/NaiveSetTheory').glob('L*.lean'))
assert re.findall(r'^import (.+)$', topics22, re.M) == ['Game.Topics.CantorTheorem']
levels23 = sorted((root/'Game/Levels/ZFCAxioms').glob('L*.lean'))
for i, lemma in [(1, 'equalOfSameMembers'), (3, 'emptyUnique'), (4, 'pairMembers'), (5, 'singletonExists'), (6, 'binaryUnionForward'), (7, 'binaryUnionBackward'), (8, 'binaryUnionExists'), (9, 'objectSubsetRefl'), (10, 'selfInPower'), (11, 'typedSeparation'), (12, 'separationSubset'), (13, 'separationRussell'), (14, 'interExists'), (15, 'diffExists'), (16, 'emptyExistsFromSeparation'), (17, 'identityUnique'), (18, 'identityUniqueOn'), (19, 'identityReplacement'), (21, 'successorSelfMem'), (22, 'infinityGivesEmpty'), (23, 'infinityFirstSuccessor'), (24, 'emptyViaInfinitySeparation'), (25, 'emptyExistsUnique'), (26, 'foundationWitness'), (27, 'noSelfMembership'), (28, 'noTwoCycle'), (29, 'noTwoCycleExists'), (30, 'foundationNoInternalPred'), (31, 'descendingRangePred'), (32, 'noDescendingWithRange'), (34, 'chooseAll'), (35, 'explicitChoice')]:
    example = expected[694+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics23, lemma
    lesson = levels23[i-1].read_text(encoding='utf-8')
    assert re.findall(r'^NewTheorem (.+)$', lesson, re.M) == ['TextII.' + lemma], (i, 'unlock')
    disabled = {'TextII.' + lemma}
    if i == 24:
        disabled.add('TextII.infinityGivesEmpty')
    rows = re.findall(r'^DisabledTheorem (.+)$', lesson, re.M)
    assert len(rows) == 1 and set(rows[0].split()) == disabled, (i, 'separation and self-use restrictions')
    assert not disabled.intersection(occurrences(example)), (i, 'proof uses disabled theorem')
supplement23 = (root/'Test/World23Supplement.lean').read_text(encoding='utf-8')
for lemma in ('familyInPower', 'unionFamily', 'nextIsSuccessor', 'emptyByRange', 'constantByChoice',
              'constantByCases', 'TextII.chooseAll', 'TextII.explicitChoice', 'explicitNext'):
    assert f'#print axioms {lemma}\n' in supplement23, lemma
assert len(list((root/'Game/Levels/ZFCAxioms').glob('L*.lean'))) == 35
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/ZFCAxioms').glob('L*.lean'))
assert re.findall(r'^import (.+)$', topics23, re.M) == ['Game.Topics.NaiveSetTheory']
assert not re.search(r'^\s*axiom\s+', topics23, re.M), 'Do not add axioms to Lean'
levels24 = sorted((root/'Game/Levels/ChoiceAxiom').glob('L*.lean'))
for i, lemma in [(1, 'choiceMem'), (2, 'sampleChoiceValid'), (3, 'noChoiceWithEmpty'), (4, 'emptyFamilyChoice'), (5, 'chooseFromValid'), (6, 'choiceExists'), (7, 'choiceInUnion'), (9, 'finiteChoiceZero'), (10, 'choiceConsValid'), (11, 'finiteChoiceStep'), (12, 'finiteChoice'), (13, 'natHasLeast'), (14, 'midpointMem'), (15, 'countableChoice'), (16, 'adjacentChoice'), (17, 'adjacentInj'), (18, 'intNotWellOrdered'), (19, 'positiveHalfMem'), (20, 'positiveIntervalNoLeast'), (21, 'unitIntervalHalfMem'), (22, 'unitIntervalNotWellOrdered'), (23, 'properThreeEmpty'), (24, 'choiceChainComparable'), (25, 'chainMaximalUpper'), (26, 'finiteChainMaximal'), (27, 'properChainBound'), (28, 'properThreeMaximal'), (29, 'leastChoiceSpec'), (30, 'leastChoiceValid'), (31, 'choiceLeastUnique'), (32, 'choiceFromLeast'), (33, 'zeroProperIdeal'), (34, 'idealUnionZero'), (35, 'idealUnionAdd'), (36, 'idealUnionMul'), (37, 'idealUnionNotOne'), (38, 'chainUnionProper'), (39, 'idealUnionBound'), (40, 'nonChainUnionNotIdeal'), (41, 'idealChainBound'), (42, 'maximalProperIdeal')]:
    src = levels24[i-1].read_text(encoding='utf-8')
    own = 'TextII.' + lemma
    introduced = {k for line in re.findall(r'^NewTheorem (.+)$', src, re.M) for k in line.split()}
    disabled = {k for line in re.findall(r'^DisabledTheorem (.+)$', src, re.M) for k in line.split()}
    assert own in introduced and disabled == {own}, (i, 'self-reference guard')
    example = expected[729+i-1]
    assert not disabled.intersection(occurrences(example)), (i, 'proof uses disabled theorem')
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics24, lemma
assert len(list((root/'Game/Levels/ChoiceAxiom').glob('L*.lean'))) == 42
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/ChoiceAxiom').glob('L*.lean'))
assert re.findall(r'^import (.+)$', topics24, re.M) == ['Game.Topics.ZFCAxioms', 'Mathlib.Order.Zorn', 'Mathlib.Order.Preorder.Finite']
assert not re.search(r'^\s*axiom\s+', topics24, re.M), 'Do not add axioms to Lean'
# Finite choice should not directly use a classical choice operator or tactic.
for p in sorted((root/'Game/Levels/ChoiceAxiom').glob('L*.lean'))[8:12]:
    assert not any('Classical.choose' in line or 'Classical.choice' in line or line.strip() == 'classical' for line in p.read_text(encoding='utf-8').splitlines() if line.startswith('  ') and not line.startswith('  Hint ')), p
levels25 = sorted((root/'Game/Levels/NaturalConstruction').glob('L*.lean'))
for i, lemma in [(1, 'selfMemSucc'), (2, 'memSuccOfMem'), (3, 'memOne'), (4, 'memTwo'), (5, 'memThree'), (6, 'oneMemTwo'), (7, 'oneSubsetTwo'), (8, 'firstTwoMem'), (9, 'threeNotMember'), (10, 'firstThreeNotInductive'), (11, 'inductiveCandidate'), (12, 'memOmega'), (13, 'omegaZero'), (14, 'omegaSucc'), (15, 'omegaInductive'), (16, 'omegaSubsetI'), (17, 'interInductive'), (18, 'natInterSubset'), (19, 'omegaSubsetAny'), (20, 'omegaIndependent'), (21, 'omegaInductionSet'), (22, 'omegaPredicateSubset'), (23, 'omegaPredicateInductive'), (24, 'omegaInduction'), (25, 'omegaMembersBase'), (26, 'omegaMembersStep'), (27, 'omegaMembers'), (28, 'adjoinZeroSubset'), (29, 'adjoinZeroInductive'), (30, 'positiveInductionSet'), (31, 'natEmpty'), (32, 'natSuccessor'), (33, 'succNotZero'), (34, 'succEqualMem'), (35, 'setSuccInjective'), (36, 'succInjectiveOfFoundation'), (39, 'addRecZero'), (40, 'addRecSucc'), (41, 'twoPlusTwo'), (42, 'addRecEqZero'), (43, 'addRecEqStep'), (44, 'addRecEq')]:
    src = levels25[i-1].read_text(encoding='utf-8')
    own = 'TextII.' + lemma
    introduced = {k for line in re.findall(r'^NewTheorem (.+)$', src, re.M) for k in line.split()}
    disabled = {k for line in re.findall(r'^DisabledTheorem (.+)$', src, re.M) for k in line.split()}
    assert own in introduced and disabled == {own}, (i, 'self-reference guard')
    example = expected[771+i-1]
    assert not disabled.intersection(occurrences(example)), (i, 'proof uses disabled theorem')
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics25, lemma
assert len(list((root/'Game/Levels/NaturalConstruction').glob('L*.lean'))) == 44
assert not any(re.search(r'^NewTactic ', p.read_text(encoding='utf-8'), re.M) for p in (root/'Game/Levels/NaturalConstruction').glob('L*.lean'))
assert re.findall(r'^import (.+)$', topics25, re.M) == ['Game.Topics.ChoiceAxiom']
assert not re.search(r'^\s*axiom\s+', topics25, re.M), 'Do not add axioms to Lean'
for p in (root/'Game/Levels/NaturalConstruction').glob('*_TwoPlusTwo.lean'):
    assert not any(re.search(r'\b(?:norm_num|omega|decide)\b', line) for line in p.read_text(encoding='utf-8').splitlines() if line.startswith('  ') and not line.startswith('  Hint ')), p
levels26 = sorted((root/'Game/Levels/NumberConstruction').glob('L*.lean'))
for i, lemma in [(1, 'intPairExample'), (2, 'intRelRefl'), (3, 'intRelSymm'), (4, 'intRelTrans'), (5, 'intMkEqOfRel'), (6, 'intRelOfMkEq'), (7, 'intExampleOne'), (8, 'intExampleTwo'), (9, 'intAddRespect'), (10, 'intAddMk'), (11, 'intAddFive'), (12, 'intMulLeft'), (13, 'intMulPairComm'), (14, 'intMulRespect'), (15, 'intMulMk'), (16, 'intNegRespect'), (17, 'intNegMk'), (18, 'fracDen'), (19, 'ratRelRefl'), (20, 'ratRelSymm'), (21, 'ratRelTrans'), (22, 'halfEq'), (23, 'rawRatFirst'), (24, 'rawRatSecond'), (25, 'rawRatNotTrans'), (26, 'ratAddLeft'), (27, 'ratAddRight'), (28, 'ratAddRespect'), (29, 'ratMulLeft'), (30, 'ratMulRight'), (31, 'ratMulRespect'), (32, 'ratAddHalf'), (33, 'ratMulHalf'), (34, 'constCauchy'), (35, 'seqRelRefl'), (36, 'seqRelSymm'), (37, 'halfErrorBound'), (38, 'seqRelTrans'), (39, 'seqMkEq'), (40, 'recipSmall'), (41, 'nearOneCauchy'), (42, 'nearOneRel'), (43, 'nearOneSame'), (44, 'constNotRel'), (45, 'rationalCutNonempty'), (46, 'rationalCutProper'), (47, 'rationalCutDownward'), (48, 'rationalCutLarger'), (49, 'rationalCutIsCut'), (50, 'cutTwoLarger'), (51, 'closedRayNotCut'), (52, 'sqrtCutNonempty'), (53, 'sqrtCutProper'), (54, 'sqrtCutDownward'), (55, 'sqrtStepDiff'), (56, 'sqrtStepSquare'), (57, 'sqrtStepLarger'), (58, 'sqrtStepBelow'), (59, 'sqrtCutLarger'), (60, 'sqrtCutIsCut'), (61, 'sqrtCutUpper'), (62, 'sqrtStepAbove'), (63, 'sqrtCutNoSup'), (64, 'natToMyIntInj'), (65, 'intToMyRatInj'), (66, 'ratToMyRealInj')]:
    example = expected[815+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics26, lemma
    level26 = levels26[i-1].read_text(encoding='utf-8')
    disabled26 = {key for line in re.findall(r'^DisabledTheorem (.+)$', level26, re.M) for key in line.split()}
    assert disabled26 == ({'TextII.' + lemma} if i in (34, 66) else set()), (i, 'per-level restrictions')
assert len(levels26) == 66
assert re.findall(r'^import (.+)$', topics26, re.M) == ['Game.Topics.NaturalConstruction', 'Mathlib.Tactic.LinearCombination', 'Mathlib.Tactic.FieldSimp']
assert not re.search(r'^\s*axiom\s+', topics26, re.M)
for i, lemma in [(1, 'shiftLeftInv'), (2, 'shiftRightInv'), (3, 'shiftBijective'), (4, 'shiftInverse'), (5, 'shiftNotAdd'), (6, 'shiftMonotone'), (7, 'shiftOrderIff'), (8, 'shiftOrderIsoApply'), (9, 'eqOrderPartial'), (10, 'chainOrderRefl'), (11, 'chainOrderAntisymm'), (12, 'chainOrderTrans'), (13, 'idPreservesOrder'), (14, 'idReverseNotPreserving'), (15, 'reflectsOrder'), (16, 'inverseMonotone'), (17, 'evenSix'), (18, 'evenAddClosed'), (19, 'evenDoubleInj'), (20, 'evenDoubleSurj'), (21, 'evenDoubleBijective'), (22, 'evenDoubleAdd'), (23, 'inversePreservesAdd'), (24, 'evenInverseAdd'), (25, 'evenAddIsoMap'), (26, 'doubleNotMul'), (27, 'oneNotEven'), (28, 'mulUnitImage'), (29, 'noMulSurj'), (30, 'noMultiplicativeBijection'), (31, 'posOneLeast'), (32, 'monotoneImageLeast'), (33, 'noMonotoneSurj'), (34, 'noOrderBijection'), (35, 'sameSizeNotOrder'), (36, 'addIsoRefl'), (37, 'addIsoSymm'), (38, 'addIsoTrans'), (39, 'intEvenAddIso')]:
    example = expected[881+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics27, lemma
assert len(list((root/'Game/Levels/StructureIsomorphisms').glob('L*.lean'))) == 39
assert re.findall(r'^import (.+)$', topics27, re.M) == ['Game.Topics.NumberConstruction', 'Mathlib.Algebra.Group.Equiv.Defs', 'Mathlib.Order.Hom.Basic']
assert not re.search(r'^\s*axiom\s+', topics27, re.M)
for i, lemma in [(1, 'reviewInterDiff'), (2, 'reviewRealNoMaximum'), (3, 'reviewSmallerPositive'), (4, 'reviewRationalSquareLogical'), (5, 'reviewImageInterOfInj'), (6, 'injOfImageInter'), (7, 'imageInterIffInjective'), (8, 'reviewImagePreimageSubset'), (9, 'reviewImagePreimageOfSurj'), (10, 'surjOfImagePreimage'), (11, 'imagePreimageIffSurjective'), (12, 'reviewClassEqIff'), (13, 'parityValuePos'), (14, 'parityMapValues'), (15, 'parityValueInj'), (16, 'parityInj'), (17, 'parityEvenPreimage'), (18, 'parityOddPreimage'), (19, 'paritySurj'), (20, 'parityBijective'), (21, 'fixedLengthFinite'), (22, 'binaryWordsCountable'), (23, 'binaryCodeExample'), (24, 'binaryCodeConsPos'), (25, 'binaryCodeConsEq'), (26, 'binaryCodeNil'), (27, 'binaryCodeStep'), (28, 'binaryCodeInj'), (29, 'binaryListsCountable'), (30, 'finiteInfiniteBits'), (31, 'noPowerBijection'), (32, 'russellImpossible'), (33, 'intAddExercise'), (34, 'intMulExercise'), (35, 'negInv'), (36, 'negEquivBijective'), (37, 'negPreservesAdd'), (38, 'negAddIso'), (39, 'negNotMonotone')]:
    example = expected[920+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics28, lemma
assert len(list((root/'Game/Levels/BasicExercises').glob('L*.lean'))) == 39
assert re.findall(r'^import (.+)$', topics28, re.M) == ['Game.Topics.StructureIsomorphisms']
assert not re.search(r'^\s*axiom\s+', topics28, re.M)
# World 28 L05: the image notation must not disappear during generation.
assert "f '' (S ∩ T) = f '' S ∩ f '' T := by" in expected[920+5-1], 'World 28 L05: missing image notation'
for i, lemma in [(1, 'productCross'), (2, 'diagonalTwoMembers'), (3, 'diagonalTwoMissing'), (4, 'productMapNotSurj'), (5, 'productMapUnitSurj'), (6, 'reviewDescendMk'), (7, 'descendInjForward'), (8, 'descendInjBackward'), (9, 'descendInjIff'), (10, 'descendSurjForward'), (11, 'descendSurjIff'), (12, 'descendRange'), (13, 'reviewRangeFiber'), (14, 'reviewQuotientRangeInj'), (15, 'reviewQuotientRangeSurj'), (16, 'reviewQuotientRangeBijective'), (17, 'quotientRangeEquivValue'), (18, 'listToFiniteSetSurj'), (19, 'reviewListCountable'), (20, 'reviewFinsetCountable'), (21, 'finiteSubsetRoundtrip'), (22, 'finiteSubsetToFinsetInj'), (23, 'finiteSubsetsCountable'), (24, 'lineToPlaneInj'), (25, 'reviewRatEnumeration'), (26, 'ratEnumSurj'), (27, 'ratIndexBetween'), (28, 'psiBitFalse'), (29, 'psiBitTrue'), (30, 'psiNeOfLt'), (31, 'psiInj'), (32, 'interleaveEven'), (33, 'interleaveOdd'), (34, 'interleaveInj'), (35, 'psiPairInj'), (36, 'planeToLineInj'), (37, 'planeLineSameSize')]:
    example = expected[959+i-1]
    assert example.replace('example ', 'theorem '+lemma+' ', 1)+'\n' in topics29, lemma
assert len(list((root/'Game/Levels/AdvancedExercises').glob('L*.lean'))) == 37
assert re.findall(r'^import (.+)$', topics29, re.M) == ['Game.Topics.BasicExercises', 'Mathlib.Data.Finset.Dedup', 'Mathlib.Data.Set.Finite.Basic', 'Mathlib.Algebra.Order.Archimedean.Basic']
assert not re.search(r'^\s*axiom\s+', topics29, re.M)
assert 'TextII.ternaryInj' in topics29 and 'TextII.schroederBernstein' in topics29
print(f'PASS: {len(early_prompts)} distinct displayed strategies in worlds 1–8, no consecutive repeats across {model_steps} model steps, 29 matching chapters.')
print(f'PASS: {len(expected)} levels, {hints} hints, {papers} paper proofs, {changes} levels using change, registered tactics/theorems/definitions, matching model solutions.')
print('Lean elaboration and actual game play are NOT checked by this script.')
