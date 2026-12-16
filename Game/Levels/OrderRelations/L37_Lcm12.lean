import Game.Topics.OrderRelations

World "OrderRelations"
Level 37
Title "最小公倍数12の整除条件"

Introduction "演習12.5の準備です。最小公倍数の数学的な性質を利用します。"

/-- 最小公倍数12の整除条件。表示された命題を証明してください。 -/
Statement (u : ℕ) : 12 ∣ u ↔ (4 ∣ u ∧ 6 ∣ u) := by
  Hint (strict := true) "4 と 6 の最小公倍数は計算すると 12 です。"
  Hint (hidden := true) "入力例：`have h : Nat.lcm 4 6 = 12 := rfl`。変数名は画面に合わせてください。"
  have h : Nat.lcm 4 6 = 12 := rfl
  Hint "12 を最小公倍数に書き換えます。"
  Hint (hidden := true) "入力例：`rw [← h]`。変数名は画面に合わせてください。"
  rw [← h]
  Hint "最小公倍数が割り切る条件を二つの整除条件に分けます。"
  Hint (hidden := true) "入力例：`exact Nat.lcm_dvd_iff`。変数名は画面に合わせてください。"
  exact Nat.lcm_dvd_iff

NewTheorem Nat.lcm_dvd_iff TextII.powersetTwoNotTotal

Conclusion "12 の倍数であることと 4 と 6 の公倍数であることが同値です。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 4 と 6 の最小公倍数は計算すると 12 です。 Lean：`have h : Nat.lcm 4 6 = 12 := rfl`\n2. 等式または同値を用いて書き換える。 12 を最小公倍数に書き換えます。 Lean：`rw [← h]`\n3. 得られた証明を現在の結論に適用する。 最小公倍数が割り切る条件を二つの整除条件に分けます。 Lean：`exact Nat.lcm_dvd_iff`"
