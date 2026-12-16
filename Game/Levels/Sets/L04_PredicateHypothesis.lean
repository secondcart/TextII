import Game.Topics.Sets

World "Sets"
Level 4
Title "所属の仮定から条件を取り出す"

Introduction "
今度は所属が仮定にあります。`change ... at` は目標ではなく指定した仮定の表現を変えます。
"

/-- 所属の仮定から条件を取り出す。 -/
Statement (x : ℝ) (hx : x ∈ TextII.squareBelowFour) : x ^ 2 < 4 := by
  Hint (strict := true) "今度は集合への所属が仮定にあります。そこを二乗の不等式に読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {x} ^ 2 < 4 at {hx}`"
  change x ^ 2 < 4 at hx
  Hint (strict := true) "書き下した所属条件そのものが、求める不等式です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 証明を振り返る
条件で定義された集合では、所属の証明に条件の証明が含まれています。今回は x が属するという仮定だけで x² < 4 が得られます。
"
