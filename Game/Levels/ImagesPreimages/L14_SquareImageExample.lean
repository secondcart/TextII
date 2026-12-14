import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 14
Title "例15.1：区間 [-2,1] の像"

Introduction "例15.1の像を、前問の負の平方根を用いた一般定理から求めます。"

/-- 例15.1：区間 [-2,1] の像。 -/
Statement : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  Hint "前問の一般定理に r=2、s=1 を代入します。"
  have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)
  Hint "数値の二乗を計算します。"
  norm_num at h
  Hint "得られた集合の等号を使います。"
  exact h

NewTheorem TextII.squareImageInterval

Conclusion "像は閉区間 [0,4] です。"
