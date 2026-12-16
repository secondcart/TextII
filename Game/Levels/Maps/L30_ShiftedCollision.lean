import Game.Topics.Maps

World "Maps"
Level 30
Title "演習13.5-C：異なる入力が同じ値を取る"

Introduction "異なる二つの実数が同じ値を取る例を構成します。"

/-- 演習13.5-C：異なる入力が同じ値を取る。表示された命題を証明してください。 -/
Statement : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  Hint "入力として1と−1を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨1, -1, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨1, -1, ?_, ?_⟩
  Hint "二つの入力は異なります。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num
  Hint "写像の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.shiftedSquare`。変数名は画面に合わせてください。"
  unfold TextII.shiftedSquare
  Hint "出力はどちらも0です。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewTheorem TextII.shiftedRestrictedRange

Conclusion "次回の単射性の否定に対応します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 入力として1と−1を選びます。 Lean：`refine ⟨1, -1, ?_, ?_⟩`\n2. 具体的な数値を計算する。 二つの入力は異なります。 Lean：`norm_num`\n3. 定義を展開する。 写像の定義を展開します。 Lean：`unfold TextII.shiftedSquare`\n4. 具体的な数値を計算する。 出力はどちらも0です。 Lean：`norm_num`"
