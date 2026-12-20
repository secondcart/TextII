import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 29
Title "像の逆像に元が増える例"

Introduction "
第28問の包含はいつも等号になるでしょうか。平方写像で `{1}` の像の逆像を考えます。1 以外に戻ってくる入力があるか探してください。
"

/-- 像の逆像に元が増える例。 -/
Statement : TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) ≠ ({1} : Set ℝ) := by
  Hint "像の逆像が元の一点集合と等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "元の一点集合にない入力で、同じ二乗の値を与えるものは何でしょうか。その入力が往復後の集合に入ることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' (\{1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩`"
  have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩
  Hint "仮定した集合の等号で一点集合への所属に書き換えます。"
  Hint (hidden := true) "入力例　`rw [{h}] at {hx}`"
  rw [h] at hx
  Hint (strict := true) "一点集合への所属を等式に直すと、先ほど選んだ入力について何が言えますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp {hx}`"
  have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp hx
  Hint "得られた二つの数の等式を計算して矛盾を示しましょう。"
  Hint (hidden := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

Conclusion "
### 紙の証明
−1 の平方は 1 の平方に等しいので、−1 は {1} の像の逆像に属します。しかし −1 は {1} の元ではありません。同じ出力をもつ別の入力が戻ってくるため、等式は成り立ちません。
"
