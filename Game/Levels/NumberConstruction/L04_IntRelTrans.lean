import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 4
Title "整数の関係：推移性"

Introduction "中間の代表元の成分を消去することで推移性を示します。整数の引き算はまだ使いません。"

/-- 整数の関係：推移性。 -/
Statement (p q r : TextII.IntPair) (hpq : TextII.intRel p q) (hqr : TextII.intRel q r) : TextII.intRel p r := by
  Hint "第一の等式を展開します。"
  change p.1 + q.2 = p.2 + q.1 at hpq
  Hint "第二の等式を展開します。"
  change q.1 + r.2 = q.2 + r.1 at hqr
  Hint "目標の等式を明示します。"
  change p.1 + r.2 = p.2 + r.1
  Hint "共通の項を消去します。"
  omega

NewTheorem TextII.intRelSymm

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
