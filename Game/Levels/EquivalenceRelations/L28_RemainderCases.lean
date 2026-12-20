import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 28
Title "剰余は四通り"

Introduction "
整数を正の 4 で割ります。負の整数を割るときも、余りはどの範囲に入るでしょうか。計算に進む前に、その範囲に入る整数を数えてみてください。
"

/-- 剰余は四通り。 -/
Statement (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  Hint "余りの下限と上限を思い出し、その間の整数に選択肢が尽きることを整数算術で確かめます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

Conclusion "
### 紙の証明
除法の余り r は 0 ≤ r < 4 を満たします。この範囲の整数は 0, 1, 2, 3 の四つだけです。たとえば −1 も 4×(−1)+3 なので余りは 3 です。
"
