import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 16
Title "負の区間の逆像は空集合"

Introduction "どの実数も負の平方を持たないので、負の区間に到達する入力は存在しません。"

/-- 負の区間の逆像は空集合。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  intro x
  Hint "左辺は平方の条件、右辺は空集合への所属です。"
  change (-4 ≤ x ^ 2 ∧ x ^ 2 ≤ -1) ↔ False
  Hint "同値の二方向を分けます。"
  constructor
  Hint "左側の条件を仮定します。"
  intro h
  Hint "平方の非負性と x² ≤ -1 は矛盾します。"
  linarith [h.2, sq_nonneg x]
  Hint "逆方向：False を仮定します。"
  intro h
  Hint "矛盾から任意の命題が従います。"
  exact False.elim h


Conclusion "逆像は空集合になる場合もあります。"
