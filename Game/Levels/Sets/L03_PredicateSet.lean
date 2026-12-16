import Game.Topics.Sets

World "Sets"
Level 3
Title "条件で定めた集合への所属"

Introduction "
Set α は定義上 α → Prop です。TextII.squareBelowFour は平方が4未満の実数全体を表します。要素を列挙しなくても集合を定義できます。
"

/-- 条件で定めた集合への所属。 -/
Statement : (1 : ℝ) ∈ TextII.squareBelowFour := by
  Hint (strict := true) "この集合に入る条件は、元を二乗すると 4 未満になることです。1 に対して書き下します。"
  Hint (hidden := true) (strict := true) "入力例　`change (1 : ℝ) ^ 2 < 4`"
  change (1 : ℝ) ^ 2 < 4
  Hint (strict := true) "1 を二乗しても 1 のままです。4 より小さいことを確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.squareBelowFour

Conclusion "
### 証明を振り返る
集合を定める条件に 1 を代入すると 1² < 4 です。この不等式が真であることが、そのまま 1 がこの集合に属する理由です。
"
