import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 14
Title "区間 [-2,1] の像"

Introduction "
平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

平方写像の例の像を、前問の負の平方根を用いた一般定理から求めます。
"

/-- 区間 [-2,1] の像。 -/
Statement : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  Hint (strict := true) "前問の一般定理に r=2、s=1 を代入します。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)`"
  have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)
  Hint (strict := true) "数値の二乗を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h}`"
  norm_num at h
  Hint (strict := true) "得られた集合の等号を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.squareImageInterval

Conclusion "
### 紙の証明
区間内で絶対値は 2 以下なので平方は 0 以上 4 以下です。逆に 0 ≤ y ≤ 4 に対して −√y は −2 以上 0 以下で、その平方は y です。よって像は [0,4] です。
"
