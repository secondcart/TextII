import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 12
Title "準備：半径1の下界"

Introduction "平方が1以上となる範囲を準備します。"

/-- 準備：半径1の下界。 -/
Statement (x : ℝ) : 1 ≤ x ^ 2 ↔ x ≤ -1 ∨ 1 ≤ x := by
  Hint "一般定理に r=1 を代入します。"
  have h := TextII.boundLeSq x 1 (by norm_num)
  Hint "`have hone : (1 : ℝ) ^ 2 = 1 := by norm_num` で、定数の二乗だけを計算します。"
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  Hint "`rw [hone] at h` で、変数の二乗には触れずに 1 の二乗だけを書き換えます。"
  rw [hone] at h
  Hint "得られた同値関係を使います。"
  exact h


Conclusion "次の逆像の計算で使います。"
