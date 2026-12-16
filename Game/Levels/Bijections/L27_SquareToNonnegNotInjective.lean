import Game.Topics.Bijections

World "Bijections"
Level 27
Title "演習14.4(2)-A：終域を変えても非単射"

Introduction "終域を非負実数に変更した平方写像について、単射性の否定を証明します。"

/-- 演習14.4(2)-A：終域を変えても非単射。 -/
Statement : ¬ Function.Injective TextII.squareToNonneg := by
  Hint "単射性を仮定します。"
  Hint (hidden := true) "入力例：`intro hf`。変数名は画面に合わせてください。"
  intro hf
  Hint (strict := true) "前問の出力の等号から入力の等号を得ます。"
  Hint (hidden := true) "入力例：`have hbad : (1 : ℝ) = -1 := hf TextII.nonnegCodomainEqual`。変数名は画面に合わせてください。"
  have hbad : (1 : ℝ) = -1 := hf TextII.nonnegCodomainEqual
  Hint "1 = -1 は矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at hbad`。変数名は画面に合わせてください。"
  norm_num at hbad

NewTheorem TextII.nonnegCodomainEqual

Conclusion "終域の変更はこの写像を単射にはしません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 単射性を仮定します。 Lean：`intro hf`\n2. 後で利用する中間結果を証明する。 前問の出力の等号から入力の等号を得ます。 Lean：`have hbad : (1 : ℝ) = -1 := hf TextII.nonnegCodomainEqual`\n3. 具体的な数値を計算する。 1 = -1 は矛盾です。 Lean：`norm_num at hbad`"
