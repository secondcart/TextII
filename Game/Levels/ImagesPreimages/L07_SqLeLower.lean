import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 7
Title "準備：平方の上界から下側の境界"

Introduction "r が非負のとき、平方の上界から x が -r より小さくないことを示します。"

/-- 準備：平方の上界から下側の境界。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  Hint "-r ≤ x が成り立たないと仮定します。"
  by_contra hn
  Hint "不等式の否定から x < -r を得ます。"
  have hlt : x < -r := lt_of_not_ge hn
  Hint "-r より x が小さいので差は正です。"
  have h1 : 0 < -r - x := by linarith
  Hint "r が非負であることと x < -r を使います。"
  have h2 : 0 < r - x := by linarith
  Hint "二つの正の因子の積は正です。"
  have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2
  Hint "積は x²-r² に等しく、平方の上界と矛盾します。"
  nlinarith only [h, hp]


Conclusion "因数分解して積の符号を調べる証明です。"
