import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 15
Title "空集合の部分集合は空集合だけ"

Introduction "
空集合と、空集合をただ一つの元として含む集合は異なります。Set Empty の元がすべて空集合と一致することを示します。
"

/-- 空集合の部分集合は空集合だけ。 -/
Statement (S : Set Empty) : S = ∅ := by
  Hint (strict := true) "集合の等号を元ごとの所属条件に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の元 x を取ると、その型は Empty です。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "Empty にはコンストラクタがないため、場合分けですべての目標が消えます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {x}`"
  cases x

NewTheorem TextII.cantorEmptyPowerUnique

Conclusion "
### 証明を振り返る
空集合の部分集合に元があると、その元は空集合にも属してしまいます。よって空集合の部分集合は空集合自身に限られます。
"
