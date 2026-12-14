import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 9
Title "平方の上界と区間の同値"

Introduction "講座の補助定理 sqLeBound を、二つの境界を別々に示した後にまとめます。"

/-- 平方の上界と区間の同値。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) : x ^ 2 ≤ r ^ 2 ↔ -r ≤ x ∧ x ≤ r := by
  Hint "同値の二方向を分けます。"
  constructor
  Hint "平方の上界を仮定します。"
  intro h
  Hint "下側と上側の境界を別々に証明します。"
  constructor
  Hint "第7問の定理で下側を証明します。"
  exact TextII.sqLeLower x r hr h
  Hint "第8問の定理で上側を証明します。"
  exact TextII.sqLeUpper x r hr h
  Hint "逆方向：区間への所属を仮定します。"
  intro h
  Hint "二つの境界を取り出します。"
  rcases h with ⟨hl, hu⟩
  Hint "下側の境界から x+r の非負性を得ます。"
  have h1 : 0 ≤ x + r := by linarith
  Hint "上側の境界から r-x の非負性を得ます。"
  have h2 : 0 ≤ r - x := by linarith
  Hint "二つの非負の因子の積は非負です。"
  have hp : 0 ≤ (x + r) * (r - x) := mul_nonneg h1 h2
  Hint "積は r²-x² に等しいので目的の不等式が従います。"
  nlinarith only [hp]

NewTheorem TextII.sqLeLower TextII.sqLeUpper

Conclusion "平方の不等式を一次不等式に変換できます。"
