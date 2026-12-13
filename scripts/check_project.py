#!/usr/bin/env python3
"""Check curriculum links, proof transcription, and availability declarations (not Lean elaboration)."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
world = root / 'Game/Levels/Propositions.lean'
files = sorted((world.parent / 'Propositions').glob('L*.lean'))
assert files, 'No levels'
world_text = world.read_text(encoding='utf-8')
imports = re.findall(r'^import Game\.Levels\.Propositions\.(\w+)$', world_text, re.M)
assert imports == [p.stem for p in files], 'World imports do not match ordered level files'
metadata = (root / 'Game/Doc/Propositions.lean').read_text(encoding='utf-8')
topics = (root / 'Game/Topics/Propositions.lean').read_text(encoding='utf-8')
registered = {kind: set(re.findall(r'^'+kind+r'Doc ([^\s]+)', metadata+'\n'+topics, re.M)) for kind in ('Tactic','Theorem','Definition')}
normalize = lambda name: name.strip('«»')
registered = {kind: {normalize(n) for n in names} for kind, names in registered.items()}
active = {kind: set() for kind in registered}
expected = []
hints = 0
for i, file in enumerate(files, 1):
    src = file.read_text(encoding='utf-8')
    assert file.name.startswith(f'L{i:02}_'), file
    assert re.search(rf'^Level {i}$', src, re.M), file
    assert re.search(r'^World "Propositions"$', src, re.M), file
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
    assert len(body)%2==0 and body, file
    steps=[]
    for hint, tactic in zip(body[::2], body[1::2]):
        assert hint.startswith('  Hint "') and hint.endswith('"'), (file,hint)
        assert tactic.startswith('  ') and not tactic.startswith('  Hint'), (file,tactic)
        assert not re.search(r'\b(sorry|admit)\b', tactic), file
        first=tactic.strip().split()[0]
        assert first in active['Tactic'], (file,first,'not yet unlocked')
        if first=='have' and ':= by exact ' in tactic:
            assert 'exact' in active['Tactic'], file
        for lemma in ('Nat.prime_two','sq_nonneg'):
            if lemma in tactic:
                assert lemma in active['Theorem'], (file,lemma)
        for definition in ('SquareNonnegative','SquareGreaterThanOne','HasGreater'):
            if first=='unfold' and definition in tactic:
                assert definition in active['Definition'], (file,definition)
        steps.append(tactic)
        hints+=1
    expected.append('example '+goal+'\n'+'\n'.join(steps))
solutions=(root/'Test/ModelSolutions.lean').read_text(encoding='utf-8')
actual=re.findall(r'^example .+?(?=\n\n|\Z)', solutions, re.S|re.M)
assert [x.strip() for x in actual]==[x.strip() for x in expected], 'ModelSolutions differs from level proofs'
assert 'import Game.Levels.Propositions' in (root/'Game.lean').read_text(encoding='utf-8')
assert 'MakeGame' in (root/'Game.lean').read_text(encoding='utf-8')
print(f'PASS: {len(files)} levels, {hints} hints, registered tactics/theorems/definitions, matching model solutions.')
print('Lean elaboration and actual game play are NOT checked by this script.')
