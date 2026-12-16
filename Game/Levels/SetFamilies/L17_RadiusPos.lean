import Game.Topics.SetFamilies

World "SetFamilies"
Level 17
Title "半径 1/n は正である"

Introduction "radius n は実数としての 1/n です。n は正の自然数なので、分母は0になりません。正の数同士の商は正です。"

/-- 半径 1/n は正である。表示された命題を証明してください。 -/
Statement (n : TextII.PositiveIndex) : 0 < TextII.radius n := by
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change 0 < 1 / (n.val : ℝ)` で半径を展開します。"
  change 0 < 1 / (n.val : ℝ)
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n` で分母の正性を得ます。"
  have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply div_pos` で分子と分母の正性を証明します。"
  apply div_pos
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "`norm_num` で 1 の正性を示します。"
  norm_num
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hn}` で分母の正性を示します。"
  exact hn

NewDefinition TextII.radius
NewTheorem div_pos TextII.indexCastPos

Conclusion "正の分母を使う後の証明に備え、半径の正性を定理にしました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 Lean：`change 0 < 1 / (n.val : ℝ)`\n2. 後で利用する中間結果を証明する。 Lean：`have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n`\n3. 結論を導く定理の前提を新たな目標とする。 Lean：`apply div_pos`\n4. 具体的な数値を計算する。 Lean：`norm_num`\n5. 得られた証明を現在の結論に適用する。 Lean：`exact hn`"
