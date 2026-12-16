import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 35
Title "演習15.5-D：逆像の像の反例"

Introduction "逆像は [-1,1] ですが、その像は [0,1] です。元の区間にある負の値が失われます。"

/-- 演習15.5-D：逆像の像の反例。 -/
Statement : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1 := by
  Hint "前二問の結果を使い、逆像の像を [0,1] に置き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.squarePreimageUnit, TextII.squareImageUnit]`。変数名は画面に合わせてください。"
  rw [TextII.squarePreimageUnit, TextII.squareImageUnit]
  Hint "[0,1] と [-1,1] が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "-1 は元の閉区間に属します。"
  Hint (hidden := true) "入力例：`have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩`。変数名は画面に合わせてください。"
  have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  Hint "集合の等号により [0,1] への所属を得ます。"
  Hint (hidden := true) "入力例：`rw [← h] at hx`。変数名は画面に合わせてください。"
  rw [← h] at hx
  Hint "閉区間への所属を不等式に展開します。"
  Hint (hidden := true) "入力例：`change 0 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 1 at hx`。変数名は画面に合わせてください。"
  change 0 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 1 at hx
  Hint "0 ≤ -1 は矛盾です。"
  Hint (hidden := true) "入力例：`linarith only [hx.1]`。変数名は画面に合わせてください。"
  linarith only [hx.1]

NewTheorem TextII.squarePreimageUnit TextII.squareImageUnit

Conclusion "逆像の像が真部分集合になる具体例を示しました。\n\n### 証明の流れとLeanの対応\n1. 等式または同値を用いて書き換える。 前二問の結果を使い、逆像の像を [0,1] に置き換えます。 Lean：`rw [TextII.squarePreimageUnit, TextII.squareImageUnit]`\n2. 仮定を置くか、任意の対象を固定する。 [0,1] と [-1,1] が等しいと仮定します。 Lean：`intro h`\n3. 後で利用する中間結果を証明する。 -1 は元の閉区間に属します。 Lean：`have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩`\n4. 等式または同値を用いて書き換える。 集合の等号により [0,1] への所属を得ます。 Lean：`rw [← h] at hx`\n5. 定義上等しい具体的な式に読み替える。 閉区間への所属を不等式に展開します。 Lean：`change 0 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 1 at hx`\n6. 線形の等式・不等式から結論を導く。 0 ≤ -1 は矛盾です。 Lean：`linarith only [hx.1]`"
