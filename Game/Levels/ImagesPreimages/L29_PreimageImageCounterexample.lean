import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 29
Title "等号が成立しない例"

Introduction "
平方写像で S を 1 だけの一点集合とします。1 と -1 は同じ値を取るため、像の逆像には -1 も含まれます。
"

/-- 等号が成立しない例。 -/
Statement : TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) ≠ ({1} : Set ℝ) := by
  Hint (strict := true) "像の逆像が元の一点集合と等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "入力 1 を証人にすると -1 も像の逆像に属します。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' (\{1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩`"
  have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩
  Hint (strict := true) "仮定した集合の等号で一点集合への所属に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}] at {hx}`"
  rw [h] at hx
  Hint (strict := true) "一点集合への所属から等号を得ます。途中で使う `-1 = 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp {hx}`"
  have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp hx
  Hint (strict := true) "-1 = 1 は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

Conclusion "
### 紙の証明
−1 の平方は 1 の平方に等しいので、−1 は {1} の像の逆像に属します。しかし −1 は {1} の元ではありません。同じ出力をもつ別の入力が戻ってくるため、等式は成り立ちません。
"
