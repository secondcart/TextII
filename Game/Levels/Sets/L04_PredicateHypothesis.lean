import Game.Topics.Sets

World "Sets"
Level 4
Title "所属の仮定から条件を取り出す"

Introduction "
今度は所属が仮定にあります。`change ... at` は目標ではなく指定した仮定の表現を変えます。
"

/-- 所属の仮定から条件を取り出す。表示された命題を証明してください。 -/
Statement (x : ℝ) (hx : x ∈ TextII.squareBelowFour) : x ^ 2 < 4 := by
  Hint "`change {x} ^ 2 < 4 at {hx}` で仮定を不等式にします。"
  change x ^ 2 < 4 at hx
  Hint "仮定とゴールが一致します。`exact {hx}`。"
  exact hx

Conclusion "
`change` はゴール、`change ... at` は指定した仮定に作用します。
"
