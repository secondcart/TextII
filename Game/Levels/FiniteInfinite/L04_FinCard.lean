import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 4
Title "Fin n の要素数"

Introduction "
第3問で有限だと分かった番号の型には、何個の元がありますか。`Fintype.card` は列挙データから要素数を読み取ります。第13回で使った `Fintype.card_fin` を思い出しましょう。
"

/-- Fin n の要素数。 -/
Statement (n : ℕ) : Fintype.card (Fin n) = n := by
  Hint "`Fin {n}` の要素数の定理を適用します。"
  Hint (hidden := true) "入力例　`simp only [Fintype.card_fin]`"
  simp only [Fintype.card_fin]

Conclusion "
### 証明を振り返る
`Fin n` の要素数は n です。n = 0 も同じ式に含まれるので、空集合から始める帰納法に使えます。
"
