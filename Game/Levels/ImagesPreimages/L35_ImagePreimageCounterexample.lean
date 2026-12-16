import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 35
Title "逆像の像の反例"

Introduction "
逆像は [-1,1] ですが、その像は [0,1] です。元の区間にある負の値が失われます。
"

/-- 逆像の像の反例。 -/
Statement : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1 := by
  Hint (strict := true) "前二問の結果を使い、逆像の像を [0,1] に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.squarePreimageUnit, TextII.squareImageUnit]`"
  rw [TextII.squarePreimageUnit, TextII.squareImageUnit]
  Hint (strict := true) "[0,1] と [-1,1] が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "-1 は元の閉区間に属します。途中で使う `-1 ∈ Icc (-1) 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩`"
  have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  Hint (strict := true) "集合の等号により [0,1] への所属を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {h}] at {hx}`"
  rw [← h] at hx
  Hint (strict := true) "0 ≤ -1 は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith only [{hx}.1]`"
  linarith only [hx.1]

NewTheorem TextII.squarePreimageUnit TextII.squareImageUnit

Conclusion "
### 紙の証明
[−1,1] の逆像は [−1,1] で、それを再度写すと [0,1] になります。−1 は最初の区間の元ですが、平方写像の値にはなりません。したがって元の集合には戻りません。
"
