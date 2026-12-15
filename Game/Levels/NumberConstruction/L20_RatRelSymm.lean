import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 20
Title "有理数の関係：対称性"

Introduction "linear_combination は等式の左辺と右辺の差を指定した係数倍して足す操作です。ここでは仮定の差の符号を反転します。"

/-- 有理数の関係：対称性。 -/
Statement (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  Hint "仮定を展開します。"
  change p.1 * q.2.val = p.2.val * q.1 at h
  Hint "目標を展開します。"
  change q.1 * p.2.val = q.2.val * p.1
  Hint "仮定の両辺の差の符号を反転させます。"
  linear_combination -h

NewTactic «linear_combination»
NewTheorem TextII.ratRelRefl

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
