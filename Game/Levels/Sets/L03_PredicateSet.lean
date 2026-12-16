import Game.Topics.Sets

World "Sets"
Level 3
Title "条件で定めた集合への所属"

Introduction "
Set α は定義上 α → Prop です。TextII.squareBelowFour は平方が4未満の実数全体を表します。要素を列挙しなくても集合を定義できます。
"

/-- 条件で定めた集合への所属。表示された命題を証明してください。 -/
Statement : (1 : ℝ) ∈ TextII.squareBelowFour := by
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (1 : ℝ) ^ 2 < 4` で所属の意味を明示します。"
  change (1 : ℝ) ^ 2 < 4
  Hint "1 の平方が4未満であることを  で確認します。"
  Hint (hidden := true) "1 の平方が4未満であることを `norm_num` で確認します。"
  norm_num

NewDefinition TextII.squareBelowFour

Conclusion "
集合の所属条件は命題関数を具体化した命題です。`change` は定義上同じ式に書き換えます。
"
