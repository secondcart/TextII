import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 34
Title "区間 [-1,1] の像"

Introduction "
T のうち実際に写像が届く値はどれでしょうか。逆像に戻ってもう一度写すと、原像をもつ元だけが残ります。

平方写像の例で負の平方根を選んだ証明を再利用します。
"

/-- 区間 [-1,1] の像。 -/
Statement : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1 := by
  Hint (strict := true) "区間の像の一般定理に r=1、s=1 を代入します。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)`"
  have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)
  Hint (strict := true) "1 の二乗を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h}`"
  norm_num at h
  Hint (strict := true) "得られた集合の等号を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

Conclusion "
### 紙の証明
−1 以上 1 以下の数を二乗すると値は 0 以上 1 以下です。逆に [0,1] の任意の数 y に対して √y が元の区間に入るので、像は [0,1] です。
"
