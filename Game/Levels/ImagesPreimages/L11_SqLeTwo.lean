import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 11
Title "準備：半径2の上界"

Introduction "例15.1で使う具体的な補助定理を準備します。"

/-- 準備：半径2の上界。 -/
Statement (x : ℝ) : x ^ 2 ≤ 4 ↔ -2 ≤ x ∧ x ≤ 2 := by
  Hint "一般定理に r=2 を代入します。2 の非負性は norm_num で証明します。"
  have h := TextII.sqLeBound x 2 (by norm_num)
  Hint "2 の二乗を 4 に計算します。"
  norm_num at h
  Hint "得られた同値関係が目標です。"
  exact h

NewTheorem TextII.boundLeSq

Conclusion "抽象的な定理を具体的な数値に適用します。"
