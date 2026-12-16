import Game.Topics.Connectives

World "Connectives"
Level 10
Title "開区間の外側を表す"

Introduction "
0 < x < 1 の否定は x ≤ 0 または x ≥ 1 です。両端の0と1を含みます。一般的な De Morgan の法則を不等式に適用し、`not_lt`（¬ a < b と b ≤ a の同値）で書き換えます。
"

/-- 開区間の外側を表す。 -/
Statement (x : ℝ) : ¬ (x > 0 ∧ x < 1) ↔ (x ≤ 0 ∨ x ≥ 1) := by
  Hint (strict := true) "二つの不等式が同時に成立しないなら、少なくとも一方が成立しません。まず連言の否定を選言に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.deMorganAnd ({x} > 0) ({x} < 1)]`"
  rw [TextII.deMorganAnd (x > 0) (x < 1)]
  Hint (strict := true) "厳密な不等式を否定すると等号も含まれます。0 と 1 がともに区間の外側になる向きに直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [not_lt, not_lt]`"
  rw [not_lt, not_lt]

NewTactic rw
NewTheorem TextII.deMorganAnd not_lt

Conclusion "
### 証明を振り返る
0 < x < 1 が成り立たないのは、下端を超えないか、上端に届くか超える場合です。したがって x ≤ 0 または 1 ≤ x です。端点の 0 と 1 もそれぞれの側に含まれます。
"
