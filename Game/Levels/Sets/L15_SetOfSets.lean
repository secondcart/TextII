import Game.Topics.Sets

World "Sets"
Level 15
Title "集合を要素とする集合"

Introduction "
整数を元とする集合 Set ℤ と、集合を元とする Set (Set ℤ) は別の型です。左辺は Set ℤ なので右辺の元になれます。
"

/-- 集合を要素とする集合。 -/
Statement : ({1} : Set ℤ) ∈ ({{1}} : Set (Set ℤ)) := by
  Hint (strict := true) "外側の集合が持つ唯一の元は、それ自体が集合です。その一元集合と左辺を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`simp`"
  simp

Conclusion "
### 証明を振り返る
外側の一元集合の唯一の元は、1 だけを含む集合です。所属の左側にある対象も集合なので、二つの集合の等号を確かめることになります。
"
