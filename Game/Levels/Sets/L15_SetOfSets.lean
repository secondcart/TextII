import Game.Topics.Sets

World "Sets"
Level 15
Title "集合を要素とする集合"

Introduction "
整数を元とする集合 Set ℤ と、集合を元とする Set (Set ℤ) は別の型です。左辺は Set ℤ なので右辺の元になれます。
"

/-- 集合を要素とする集合。表示された命題を証明してください。 -/
Statement : ({1} : Set ℤ) ∈ ({{1}} : Set (Set ℤ)) := by
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "一点集合への所属を `simp` で簡約します。"
  simp

Conclusion "
型が一致しているので、この所属は正しく命題を構成します。整数の集合 A に対して Set ℤ 型の一点集合を A の元として書くと型エラーになります。型エラーと偽は異なります。
"
