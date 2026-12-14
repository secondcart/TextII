import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 35
Title "演習15.5-D：逆像の像の反例"

Introduction "逆像は [-1,1] ですが、その像は [0,1] です。元の区間にある負の値が失われます。"

/-- 演習15.5-D：逆像の像の反例。 -/
Statement : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1 := by
  Hint "前二問の結果を使い、逆像の像を [0,1] に置き換えます。"
  rw [TextII.squarePreimageUnit, TextII.squareImageUnit]
  Hint "[0,1] と [-1,1] が等しいと仮定します。"
  intro h
  Hint "-1 は元の閉区間に属します。"
  have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  Hint "集合の等号により [0,1] への所属を得ます。"
  rw [← h] at hx
  Hint "閉区間への所属を不等式に展開します。"
  change 0 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 1 at hx
  Hint "0 ≤ -1 は矛盾です。"
  linarith only [hx.1]

NewTheorem TextII.squarePreimageUnit TextII.squareImageUnit

Conclusion "逆像の像が真部分集合になる具体例を示しました。"
