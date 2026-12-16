#!/usr/bin/env python3
"""After lake build, run GameServer's actual hint matcher at every model step."""
from pathlib import Path
import json
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / '.lake/gamedata'
HEADER = '''
import Game
import GameServer.CheckProof.FindHints

set_option linter.all false
set_option maxHeartbeats 3000000

open Lean Meta Elab Tactic GameServer in
elab "checkTextIIHint" world:str idx:num step:num expected:str : tactic => withMainContext do
  let some lv ← getLevel? ⟨`MyGame, world.getString.toName, idx.getNat⟩
    | throwError "level not found"
  let hs ← findHints (← getMainGoal) lv
  let prompt := hs.filter (!·.hidden)
  let code := (hs.filter (·.hidden)).map (·.text)
  let need := "入力例　`" ++ expected.getString ++ "`"
  unless prompt.size == 1 && prompt.all (fun h => !h.text.trimAscii.isEmpty) && code == #[need] do
    throwError "Hint mismatch at {world.getString} {idx.getNat}, step {step.getNat}: expected one visible hint and {need}, got {repr (hs.map (·.text))}"

open Set
open scoped Topology BigOperators
universe cantorU
'''


def main():
    game = json.loads((DATA / 'game.json').read_text(encoding='utf-8'))
    root_text = (ROOT / 'Game.lean').read_text(encoding='utf-8')
    edges = set(re.findall(r'^Dependency (\w+) → (\w+)$', root_text, re.M))
    assert set(map(tuple, game['worlds']['edges'])) == edges, 'Unexpected automatic world dependency'
    assert game['tile']['languages'] == ['ja'], 'Language mismatch'
    chunks = [HEADER]
    levels = steps = 0
    for world in re.findall(r'^import Game\.Levels\.(\w+)$', root_text, re.M):
        files = sorted((ROOT / 'Game/Levels' / world).glob('L*.lean'))
        assert len(files) == game['worldSize'][world]
        for index, file in enumerate(files, 1):
            src = file.read_text(encoding='utf-8')
            data = json.loads((DATA / f'level__{world}__{index}.json').read_text(encoding='utf-8'))
            assert data['module'] == f'Game.Levels.{world}.{file.stem}', file
            assert data['title'] == re.search(r'^Title "(.*)"', src, re.M)[1], file
            assert data['introduction'].strip() and data['conclusion'].strip(), file
            if 'lemmas' in data:
                assert data['lemmas'] == data['theorems'], file
            sig, solution = src.split('\nStatement ', 1)[1].split(' := by\n', 1)
            lines = solution.split('\n\n', 1)[0].splitlines()
            proof = [s.strip() for s in lines if not s.startswith(('  Hint ', '  -- '))]
            chunks.append(f'\n-- {world} {index}\nexample {sig} := by')
            if 'open scoped Classical\n' in src:
                chunks.append('  classical')
            for step, tactic in enumerate(proof, 1):
                expected = json.dumps(tactic, ensure_ascii=False)
                chunks.append(f'  checkTextIIHint "{world}" {index} {step} {expected}')
                chunks.append('  ' + tactic)
            levels += 1
            steps += len(proof)
    assert levels == game['tile']['levels'] == len(list(DATA.glob('level__*.json')))
    with tempfile.TemporaryDirectory(dir=ROOT / '.lake') as folder:
        target = Path(folder) / 'CheckHints.lean'
        target.write_text('\n'.join(chunks) + '\n', encoding='utf-8')
        subprocess.run(['lake', 'env', 'lean', str(target)], cwd=ROOT, check=True)
    print(f'PASS: {levels} levels, {steps} model steps with one strategy and one matching hidden input.')


if __name__ == '__main__':
    main()
