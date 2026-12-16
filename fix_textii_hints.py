#!/usr/bin/env python3
"""TextII の隠しヒントで二重にエスケープされた開き波括弧を修正する。
TextII のルートで python3 fix_textii_hints.py を実行。--check なら変更せず確認。
"""
from pathlib import Path
import argparse
import os
import stat
import tempfile

PREFIX = '  Hint (hidden := true) "入力例：`'
DOUBLE = r'\\{'
SINGLE = r'\{'
LOOP = '        for hint, hidden, tactic in zip(body[::3], body[1::3], body[2::3]):'
CHECK = r'''            # Escape literal braces once in interpolated Hint strings.
            if hidden.startswith('  Hint (hidden := true) "入力例：`'):
                code = tactic.strip().replace('\\', '\\\\').replace('"', '\\"').replace('{', r'\{')
                assert hidden.startswith('  Hint (hidden := true) "入力例：`' + code + '`'), (
                    file, 'hidden input differs from tactic or has incorrect escaping', hidden, tactic)
'''


def replace_file(path, original, changed):
    # 既存の改行とアクセス権を維持し、ファイルごとに置き換える。
    if path.is_symlink() or path.read_bytes() != original:
        raise SystemExit(f'処理中に変更されたファイルを保護するため中断しました。{path}')
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        pending = Path(tmp.name)
        try:
            tmp.write(changed)
            tmp.flush()
            os.chmod(pending, stat.S_IMODE(path.stat().st_mode))
            tmp.close()
            os.replace(pending, path)
        finally:
            if pending.exists():
                pending.unlink()


def main():
    parser = argparse.ArgumentParser(description='TextII の隠しヒントを修正します。')
    parser.add_argument('project', type=Path, nargs='?', default=Path.cwd(), help='TextII のルート')
    parser.add_argument('--check', action='store_true', help='変更せずに対象を確認します')
    options = parser.parse_args()
    root = options.project.resolve()
    checker = root / 'scripts/check_project.py'
    paths = sorted((root / 'Game/Levels').glob('*/L*.lean'))
    if not (root / 'Game.lean').is_file() or not paths or not checker.is_file():
        parser.error('Game.lean のある TextII ディレクトリで実行してください。')

    changes = []
    hints = braces = 0
    conflicts = []
    for path in paths:
        original = path.read_bytes()
        lines = original.decode('utf-8').splitlines(keepends=True)
        for i, line in enumerate(lines):
            if not line.startswith(PREFIX) or DOUBLE not in line:
                continue
            # 直後の解答と比較し、開き波括弧の余分なバックスラッシュだけを除く。
            # 差集合のバックスラッシュ、変数の補間、証明、解説は変更しない。
            tactic = lines[i + 1].strip() if i + 1 < len(lines) else ''
            expected = tactic.replace('\\', '\\\\').replace('"', '\\"').replace('{', SINGLE)
            old, sep, rest = line[len(PREFIX):].partition('`')
            if not sep or old.replace(DOUBLE, SINGLE) != expected:
                conflicts.append(f'{path.relative_to(root)} の {i+1} 行目')
                continue
            if expected != old:
                lines[i] = PREFIX + expected + sep + rest
                hints += 1
                braces += old.count(DOUBLE)
        changed = ''.join(lines).encode('utf-8')
        if changed != original:
            changes.append((path, original, changed))
    if conflicts:
        raise SystemExit('隠しヒントと模範解答が異なるため、変更せずに中止しました。\n' + '\n'.join(conflicts))
    if not changes:
        print(f'{len(paths)} 問を確認しました。修正対象のヒントはありません。')
        return 0

    print(f'修正対象は {len(changes)} 問、隠しヒント {hints} 件、波括弧 {braces} 箇所です。')
    original = checker.read_bytes()
    text = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in text else '\n'
    anchor = LOOP + newline
    if text.count(anchor) == 1 and CHECK.strip() not in text.replace('\r\n', '\n'):
        patched = text.replace(anchor, anchor + CHECK.replace('\n', newline), 1)
        compile(patched, str(checker), 'exec')
        changes.append((checker, original, patched.encode('utf-8')))
        print('scripts/check_project.py に入力例と模範解答を照合する検査を追加します。')
    if any(p.is_symlink() or root not in p.resolve().parents for p, _, _ in changes):
        raise SystemExit('修正対象のパスを確認できません。変更せずに中止しました。')
    if options.check:
        print('確認のみで終了しました。')
        return 1
    for path, original, changed in changes:
        replace_file(path, original, changed)
    print('修正完了。python3 scripts/check_project.py と lake build で確認できます。')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
