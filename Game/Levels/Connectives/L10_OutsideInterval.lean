import Game.Topics.Connectives

World "Connectives"
Level 10
Title "開区間の外側を表す"

Introduction "
0 < x < 1 の否定は x ≤ 0 または x ≥ 1 です。両端の0と1を含みます。一般的な De Morgan の法則を不等式に適用し、`not_lt`（¬ a < b と b ≤ a の同値）で書き換えます。
"

/-- 開区間の外側を表す。表示された命題を証明してください。 -/
Statement (x : ℝ) : ¬ (x > 0 ∧ x < 1) ↔ (x ≤ 0 ∨ x ≥ 1) := by
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [TextII.deMorganAnd (x > 0) (x < 1)]` で連言の否定を選言にします。"
  rw [TextII.deMorganAnd (x > 0) (x < 1)]
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [not_lt, not_lt]` で二つの不等式の否定を書き換えます。"
  rw [not_lt, not_lt]

NewTactic rw
NewTheorem TextII.deMorganAnd not_lt

Conclusion "
一般的な論理法則を具体的な命題に適用できました。`x ≤ 0 ∧ x ≥ 1` ではありません。x = 2 を代入して違いを確認しましょう。
"
