import Game.Topics.OrderRelations

World "OrderRelations"
Level 37
Title "最小公倍数12の整除条件"

Introduction "
順序を「割り切る」と定めると上界は公倍数です。最小上界を調べるには、すべての公倍数を割り切るかを確認します。

整除順序の問題の準備です。最小公倍数の数学的な性質を利用します。
"

/-- 最小公倍数12の整除条件。 -/
Statement (u : ℕ) : 12 ∣ u ↔ (4 ∣ u ∧ 6 ∣ u) := by
  Hint (strict := true) "4 と 6 の最小公倍数は計算すると 12 です。"
  Hint (hidden := true) (strict := true) "入力例　`have h : Nat.lcm 4 6 = 12 := rfl`"
  have h : Nat.lcm 4 6 = 12 := rfl
  Hint (strict := true) "12 を最小公倍数に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {h}]`"
  rw [← h]
  Hint (strict := true) "最小公倍数が割り切る条件を二つの整除条件に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Nat.lcm_dvd_iff`"
  exact Nat.lcm_dvd_iff

NewTheorem Nat.lcm_dvd_iff TextII.powersetTwoNotTotal

Conclusion "
### 証明を振り返る
4 と 6 の最小公倍数は 12 です。したがって両方の倍数であることと 12 の倍数であることが同値になります。
"
