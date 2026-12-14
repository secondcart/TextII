import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 8
Title "準備：平方の上界から上側の境界"

Introduction "前問と対になる上側の境界の証明です。"

/-- 準備：平方の上界から上側の境界。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  Hint "x ≤ r が成り立たないと仮定します。"
  by_contra hn
  Hint "否定から r < x を得ます。"
  have hlt : r < x := lt_of_not_ge hn
  Hint "x-r が正であることを示します。"
  have h1 : 0 < x - r := by linarith
  Hint "r の非負性を使って x+r が正と示します。"
  have h2 : 0 < x + r := by linarith
  Hint "正の因子の積は正です。"
  have hp : 0 < (x - r) * (x + r) := mul_pos h1 h2
  Hint "x²-r² が正になり、仮定と矛盾します。"
  nlinarith only [h, hp]


Conclusion "二つの境界がそろいました。"
