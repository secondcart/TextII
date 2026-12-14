import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 34
Title "演習15.5-C：区間 [-1,1] の像"

Introduction "例15.1で負の平方根を選んだ証明を再利用します。"

/-- 演習15.5-C：区間 [-1,1] の像。 -/
Statement : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1 := by
  Hint "区間の像の一般定理に r=1、s=1 を代入します。"
  have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)
  Hint "1 の二乗を計算します。"
  norm_num at h
  Hint "得られた集合の等号を使います。"
  exact h


Conclusion "逆像の像を求める準備ができました。"
