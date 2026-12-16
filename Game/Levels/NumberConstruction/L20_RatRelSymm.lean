import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 20
Title "有理数の関係：対称性"

Introduction "
linear_combination は等式の左辺と右辺の差を指定した係数倍して足す操作です。ここでは仮定の差の符号を反転します。
"

/-- 有理数の関係：対称性。 -/
Statement (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  Hint (strict := true) "仮定を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.ratRel_iff] at {h}`"
  rw [TextII.ratRel_iff] at h
  Hint (strict := true) "目標を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.ratRel_iff]`"
  rw [TextII.ratRel_iff]
  Hint (strict := true) "仮定の両辺の差の符号を反転させます。"
  Hint (hidden := true) (strict := true) "入力例　`linear_combination -{h}`"
  linear_combination -h

NewTactic «linear_combination»
NewTheorem TextII.ratRelRefl

Conclusion "
### 証明を振り返る
分数を入れ替えても比較する二つの交差積は同じです。等式の向きと積の順序を整えれば対称性が従います。
"
