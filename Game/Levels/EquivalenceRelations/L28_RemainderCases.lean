import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 28
Title "剰余は四通り"

Introduction "
負の整数も含めて考えます。正の 4 で割った余りにはどのような範囲の制約があるでしょうか。
"

/-- 剰余は四通り。 -/
Statement (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  Hint (strict := true) "定数4による整数の剰余について四通りの可能性を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

Conclusion "
### 紙の証明
除法の余り r は 0 ≤ r < 4 を満たします。この範囲の整数は 0, 1, 2, 3 の四つだけです。たとえば −1 も 4×(−1)+3 なので余りは 3 です。
"
