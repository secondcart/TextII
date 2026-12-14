import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 29
Title "演習15.4-B：等号が成立しない例"

Introduction "平方写像で S を 1 だけの一点集合とします。1 と -1 は同じ値を取るため、像の逆像には -1 も含まれます。"

/-- 演習15.4-B：等号が成立しない例。 -/
Statement : TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) ≠ ({1} : Set ℝ) := by
  Hint "像の逆像が元の一点集合と等しいと仮定します。"
  intro h
  Hint "入力 1 を証人にすると -1 も像の逆像に属します。"
  have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩
  Hint "仮定した集合の等号で一点集合への所属に書き換えます。"
  rw [h] at hx
  Hint "一点集合への所属から等号を得ます。"
  have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp hx
  Hint "-1 = 1 は矛盾です。"
  norm_num at hbad


Conclusion "像の逆像には元の集合になかった入力が追加されることがあります。"
