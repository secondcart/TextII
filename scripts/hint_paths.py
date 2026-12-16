"""Read TextII's flat proofs, shared prompts and short have/rcases detours."""
from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Detour:
    step: int  # Index in the main proof, starting at zero
    name: str
    value: str
    hint: str
    hidden: str
    destruct: str

    def rcases(self, term):
        return self.destruct.strip().replace(f'rcases {self.name} ', f'rcases {term} ', 1)

    def tactics(self, name):
        return [f'have {name} := {self.value}', self.rcases(name)]


def parse_steps(lines, file):
    """Keep the main solution unchanged. Each detour replaces one rcases."""
    groups, sources, branches = [], {}, []
    pos = 0
    while pos < len(lines):
        if lines[pos] == '  Branch':
            block = lines[pos+1:pos+5]
            assert len(block) == 4 and all(s.startswith('    ') for s in block), (file, block)
            have, hint, hidden, destruct = [s[2:] for s in block]
            m = re.fullmatch(r'  have (\w+) := (.+)', have)
            assert m and destruct.startswith(f'  rcases {m[1]} with '), (file, block)
            branches.append(Detour(len(groups), m[1], m[2], hint, hidden, destruct))
            pos += 5
            continue
        same = re.fullmatch(r'  -- 第(\d+)手と共通のヒント（変数名はゴールに合わせて表示）', lines[pos])
        if same:
            sources[len(groups)] = int(same[1]) - 1
            groups.append((None, None, lines[pos+1]))
            pos += 2
        else:
            assert pos+2 < len(lines), (file, lines[pos:])
            groups.append(tuple(lines[pos:pos+3]))
            pos += 3
    assert any(row[0] for row in groups), file
    for source in sources.values():
        assert 0 <= source < len(groups) and source not in sources, (file, source)
    for branch in branches:
        assert branch.step < len(groups), (file, branch)
        direct = branch.rcases(branch.value)
        assert (
            direct.replace(', ', ',') == groups[branch.step][2].strip().replace(', ', ',')
        ), (file, 'detour must rejoin the model proof', direct)
    return groups, sources, branches
