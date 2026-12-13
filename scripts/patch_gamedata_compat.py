#!/usr/bin/env python3
"""Add the legacy lemmas field to generated game data without overriding conflicts."""
import json
from pathlib import Path

base = Path(__file__).resolve().parents[1] / '.lake/gamedata'
levels = sorted(base.glob('level__*.json'))
if not levels:
    raise SystemExit('No generated level JSON files; run lake build first.')
files = [base / 'inventory.json', *levels]
updates = []
for path in files:
    data = json.loads(path.read_text(encoding='utf-8'))
    if not isinstance(data.get('theorems'), list):
        raise SystemExit(f'Invalid theorems field: {path}')
    if 'lemmas' in data:
        if data['lemmas'] != data['theorems']:
            raise SystemExit(f'Conflicting lemmas field: {path}')
    else:
        data['lemmas'] = data['theorems']
        updates.append((path, data))
for path, data in updates:
    path.write_text(json.dumps(data, ensure_ascii=False) + '\n', encoding='utf-8')
print(f'Level files: {len(levels)}; patched: {len(updates)}; already compatible: {len(files)-len(updates)}')
