import Game.Doc.CoreObjects
import Game.Topics.OrderRelations

World "OrderRelations"
Level 37
Title "最小公倍数12の整除条件"

Introduction "
第5問の整除順序に戻る前に、自然数で公倍数の条件を調べます。`Nat.lcm 4 6` は 4 と 6 の最小公倍数です。「最小公倍数が u を割り切る」を、二つの整除に言い換えましょう。
"

/-- 最小公倍数12の整除条件。 -/
Statement (u : ℕ) : 12 ∣ u ↔ (4 ∣ u ∧ 6 ∣ u) := by
  Hint (strict := true) "4 と 6 の最小公倍数は計算すると 12 です。"
  Hint (hidden := true) (strict := true) "入力例　`have h : Nat.lcm 4 6 = 12 := rfl`"
  have h : Nat.lcm 4 6 = 12 := rfl
  Hint "12 を最小公倍数に書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {h}]`"
  rw [← h]
  Hint "最小公倍数が割り切る条件を二つの整除条件に分けます。"
  Hint (hidden := true) "入力例　`exact Nat.lcm_dvd_iff`"
  exact Nat.lcm_dvd_iff

NewDefinition Nat.lcm
NewTheorem Nat.lcm_dvd_iff TextII.powersetTwoNotTotal

Conclusion "
### 証明を振り返る
4 と 6 の最小公倍数は 12 です。したがって両方の倍数であることと 12 の倍数であることが同値になります。
"
