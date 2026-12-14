import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 33
Title "演習15.5-B：区間 [-1,1] の逆像"

Introduction "平方の非負性から下側の条件は自動的に成立します。"

/-- 演習15.5-B：区間 [-1,1] の逆像。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  intro x
  Hint "両辺の所属を不等式に展開します。"
  change (-1 ≤ x ^ 2 ∧ x ^ 2 ≤ 1) ↔ (-1 ≤ x ∧ x ≤ 1)
  Hint "半径1について平方の上界の定理を使います。"
  have hb := TextII.sqLeBound x 1 (by norm_num)
  Hint "`have hone : (1 : ℝ) ^ 2 = 1 := by norm_num` で、定数の二乗だけを計算します。"
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  Hint "`rw [hone] at hb` で、変数の二乗には触れずに 1 の二乗だけを書き換えます。"
  rw [hone] at hb
  Hint "同値の二方向を分けます。"
  constructor
  Hint "左辺の条件を仮定します。"
  intro h
  Hint "平方の上界を区間への所属に変換します。"
  exact hb.mp h.2
  Hint "逆方向：区間への所属を仮定します。"
  intro h
  Hint "平方の下界と上界を示します。"
  constructor
  Hint "平方は非負なので -1 以上です。"
  linarith [sq_nonneg x]
  Hint "区間の所属から平方の上界を得ます。"
  exact hb.mpr h


Conclusion "逆像は [-1,1] です。"
