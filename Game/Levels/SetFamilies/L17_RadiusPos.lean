import Game.Topics.SetFamilies

World "SetFamilies"
Level 17
Title "半径 1/n は正である"

Introduction "radius n は実数としての 1/n です。n は正の自然数なので、分母は0になりません。正の数同士の商は正です。"

/-- 半径 1/n は正である。表示された命題を証明してください。 -/
Statement (n : TextII.PositiveIndex) : 0 < TextII.radius n := by
  Hint "`change 0 < 1 / (n.val : ℝ)` で半径を展開します。"
  change 0 < 1 / (n.val : ℝ)
  Hint "`have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n` で分母の正性を得ます。"
  have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n
  Hint "`apply div_pos` で分子と分母の正性を証明します。"
  apply div_pos
  Hint "`norm_num` で 1 の正性を示します。"
  norm_num
  Hint "`exact {hn}` で分母の正性を示します。"
  exact hn

NewDefinition TextII.radius
NewTheorem div_pos TextII.indexCastPos

Conclusion "正の分母を使う後の証明に備え、半径の正性を定理にしました。"
