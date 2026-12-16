import Game.Topics.Bijections

World "Bijections"
Level 7
Title "平方写像は単射でない"

Introduction "異なる入力 1 と -1 が同じ値を取ることを使います。hf の暗黙引数は出力の等号から推論されます。"

/-- 平方写像は単射でない。 -/
Statement : ¬ Function.Injective TextII.squareMap := by
  Hint "平方写像が単射だと仮定します。"
  Hint (hidden := true) "入力例：`intro hf`。変数名は画面に合わせてください。"
  intro hf
  Hint (strict := true) "前問の出力の等号を hf に渡して入力の等号を得ます。"
  Hint (hidden := true) "入力例：`have hbad : (1 : ℝ) = -1 := hf TextII.squareEqualValues`。変数名は画面に合わせてください。"
  have hbad : (1 : ℝ) = -1 := hf TextII.squareEqualValues
  Hint "1 = -1 は矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at hbad`。変数名は画面に合わせてください。"
  norm_num at hbad

NewTheorem TextII.squareEqualValues

Conclusion "非単射性の証明には、異なる入力で出力が一致する反例が一つあれば十分です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 平方写像が単射だと仮定します。 Lean：`intro hf`\n2. 後で利用する中間結果を証明する。 前問の出力の等号を hf に渡して入力の等号を得ます。 Lean：`have hbad : (1 : ℝ) = -1 := hf TextII.squareEqualValues`\n3. 具体的な数値を計算する。 1 = -1 は矛盾です。 Lean：`norm_num at hbad`"
