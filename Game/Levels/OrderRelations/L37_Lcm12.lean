import Game.Topics.OrderRelations

World "OrderRelations"
Level 37
Title "最小公倍数12の整除条件"

Introduction "演習12.5の準備です。最小公倍数の数学的な性質を利用します。"

/-- 最小公倍数12の整除条件。表示された命題を証明してください。 -/
Statement (u : ℕ) : 12 ∣ u ↔ (4 ∣ u ∧ 6 ∣ u) := by
  Hint "4 と 6 の最小公倍数は計算すると 12 です。"
  have h : Nat.lcm 4 6 = 12 := rfl
  Hint "12 を最小公倍数に書き換えます。"
  rw [← h]
  Hint "最小公倍数が割り切る条件を二つの整除条件に分けます。"
  exact Nat.lcm_dvd_iff

NewTheorem Nat.lcm_dvd_iff TextII.powersetTwoNotTotal

Conclusion "12 の倍数であることと 4 と 6 の公倍数であることが同値です。"
