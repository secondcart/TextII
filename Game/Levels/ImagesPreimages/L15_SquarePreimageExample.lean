import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 15
Title "例15.1：区間 [1,4] の逆像"

Introduction "像と異なり新しい入力を選ばず、固定した入力の所属条件を変形します。"

/-- 例15.1：区間 [1,4] の逆像。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  intro x
  Hint "逆像・閉区間・和集合の所属を展開します。"
  change (1 ≤ x ^ 2 ∧ x ^ 2 ≤ 4) ↔ (-2 ≤ x ∧ x ≤ -1) ∨ (1 ≤ x ∧ x ≤ 2)
  Hint "平方の上下の不等式を一次不等式に変換します。"
  rw [TextII.oneLeSq x, TextII.sqLeTwo x]
  Hint "同値の二方向を分けます。"
  constructor
  Hint "左側の条件を仮定します。"
  intro h
  Hint "二つの範囲の選言と上下の境界を取り出します。"
  rcases h with ⟨h, hl, hu⟩
  Hint "負の側か正の側かで場合分けします。"
  rcases h with hn | hp
  Hint "負の区間の所属を組み立てます。"
  exact Or.inl ⟨hl, hn⟩
  Hint "正の区間の所属を組み立てます。"
  exact Or.inr ⟨hp, hu⟩
  Hint "逆方向：二つの区間の和集合に属すると仮定します。"
  intro h
  Hint "どちらの区間に属するかを分けます。"
  rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
  Hint "負の側では残りの上側の境界を証明します。"
  refine ⟨Or.inl hu, hl, ?_⟩
  Hint "x ≤ -1 なら x ≤ 2 です。"
  linarith
  Hint "正の側では残りの下側の境界を証明します。"
  refine ⟨Or.inr hl, ?_, hu⟩
  Hint "1 ≤ x なら -2 ≤ x です。"
  linarith


Conclusion "逆像は [-2,-1] と [1,2] の和集合です。"
