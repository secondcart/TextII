import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 35
Title "逆像の像の反例"

Introduction "
第33・34問の二つの操作をつなげます。[−1, 1] の逆像を写し直すと、元の区間のどの点が戻ってこないでしょうか。等号を否定できる点を一つ探してください。
"

/-- 逆像の像の反例。 -/
Statement : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1 := by
  Hint "第33・34問の等式を内側の操作から順に適用すると、どの区間どうしの比較になりますか。"
  Hint (hidden := true) "入力例　`rw [TextII.squarePreimageUnit, TextII.squareImageUnit]`"
  rw [TextII.squarePreimageUnit, TextII.squareImageUnit]
  Hint "二つの区間が一致すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "元の区間のどの点を選ぶと、写し直した区間に入らないことがすぐに分かりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩`"
  have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  Hint "仮定した集合の等号を使い、選んだ点の所属先を書き換えましょう。"
  Hint (hidden := true) "入力例　`rw [← {h}] at {hx}`"
  rw [← h] at hx
  Hint "書き換えた所属条件の下端と、選んだ点は両立しますか。"
  Hint (hidden := true) "入力例　`linarith only [{hx}.1]`"
  linarith only [hx.1]

NewTheorem TextII.squarePreimageUnit TextII.squareImageUnit

Conclusion "
### 紙の証明
[−1, 1] の逆像は [−1, 1] で、写し直すと [0, 1] になります。例えば −1 は元の区間に属しますが、平方写像の値にはなりません。第33・34問を使ったこの計算は排中律に依存します。反例を一つ示すだけなら、平方の非負性からも直接示せます。
"
