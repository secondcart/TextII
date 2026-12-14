import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 13
Title "区間の像：負の平方根を選ぶ一般形"

Introduction "例15.1と演習15.5で同じ証明を使えるよう、0 ≤ s ≤ r の閉区間 [-r,s] の像を求めます。正の平方根は s を超える場合があるので、負の平方根を選びます。"

/-- 区間の像：負の平方根を選ぶ一般形。 -/
Statement (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "任意の出力 y を取ります。"
  intro y
  Hint "像と二つの閉区間の所属条件を展開します。"
  change (∃ x : ℝ, (-r ≤ x ∧ x ≤ s) ∧ x ^ 2 = y) ↔ (0 ≤ y ∧ y ≤ r ^ 2)
  Hint "同値の二方向を分けます。"
  constructor
  Hint "左から右：像への所属を仮定します。"
  intro h
  Hint "入力 x と上下の境界、出力の等号を取り出します。"
  rcases h with ⟨x, ⟨hl, hu⟩, heq⟩
  Hint "x ≤ s ≤ r を使います。"
  have hur : x ≤ r := by linarith
  Hint "平方の上界を一般定理で得ます。"
  have hb : x ^ 2 ≤ r ^ 2 := (TextII.sqLeBound x r hr).mpr ⟨hl, hur⟩
  Hint "平方は非負です。"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "y の下界と上界を証明します。"
  constructor
  Hint "y は平方なので非負です。"
  nlinarith only [hn, heq]
  Hint "平方の上界と等号から y の上界を得ます。"
  nlinarith only [hb, heq]
  Hint "右から左：y が閉区間に属すると仮定します。"
  intro h
  Hint "y の非負性と上界を取り出します。"
  rcases h with ⟨hy0, hyr⟩
  Hint "平方根は非負です。"
  have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  Hint "y が非負なので平方根の二乗は y です。"
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  Hint "負の平方根の平方も r² 以下です。"
  have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]
  Hint "負の平方根の上下の境界を得ます。"
  have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb
  Hint "証人に負の平方根を選び、残る上界と出力の等号を示します。"
  refine ⟨-Real.sqrt y, ⟨hx.1, ?_⟩, ?_⟩
  Hint "負の平方根は 0 以下で、s は非負です。"
  linarith only [hroot, hs]
  Hint "負の平方根の平方は y です。"
  nlinarith only [hsq]

NewTheorem TextII.sqLeTwo TextII.oneLeSq

Conclusion "選んだ証人が指定した区間に属することまで証明しました。"
