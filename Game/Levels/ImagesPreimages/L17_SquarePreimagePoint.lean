import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 17
Title "一点集合の逆像は二点になる"

Introduction "平方写像は全単射ではありませんが、一点集合の逆像は求められます。"

/-- 一点集合の逆像は二点になる。 -/
Statement : TextII.squareMap ⁻¹' ({4} : Set ℝ) = ({-2, 2} : Set ℝ) := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  intro x
  Hint "逆像と一点集合の所属を展開します。"
  change x ^ 2 = 4 ↔ x ∈ ({-2, 2} : Set ℝ)
  Hint "二点集合の所属を二つの等号の選言に変換します。"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "同値の二方向を分けます。"
  constructor
  Hint "平方が4であると仮定します。"
  intro h
  Hint "平方の上界を得ます。"
  have h1 : x ^ 2 ≤ 4 := by nlinarith only [h]
  Hint "x の上下の境界を得ます。"
  have hb := (TextII.sqLeTwo x).mp h1
  Hint "平方の下界を得ます。"
  have h2 : (2 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [h]
  Hint "x が負側または正側の範囲に入ることを得ます。"
  have hc := (TextII.boundLeSq x 2 (by norm_num)).mp h2
  Hint "負側と正側に分けます。"
  rcases hc with hn | hp
  Hint "負側では x = -2 を示します。"
  left
  Hint "二つの境界から等号が従います。"
  linarith only [hb.1, hn]
  Hint "正側では x = 2 を示します。"
  right
  Hint "二つの境界から等号が従います。"
  linarith only [hb.2, hp]
  Hint "逆方向：x が -2 または 2 に等しいと仮定します。"
  intro h
  Hint "二つの場合に分けます。"
  rcases h with hn | hp
  Hint "x を -2 に置き換えます。"
  subst x
  Hint "負の数の平方を計算します。"
  norm_num
  Hint "x を 2 に置き換えます。"
  subst x
  Hint "正の数の平方を計算します。"
  norm_num


Conclusion "一点集合の逆像には複数の元が含まれることがあります。"
