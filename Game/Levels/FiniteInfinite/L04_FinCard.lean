import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 4
Title "Fin n の要素数"

Introduction "
Fintype.card は列挙データをもとに要素数を表します。第13回で学んだ Fintype.card_fin を使います。
"

/-- Fin n の要素数。 -/
Statement (n : ℕ) : Fintype.card (Fin n) = n := by
  Hint (strict := true) "Fin {n} の要素数の定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Fintype.card_fin]`"
  simp only [Fintype.card_fin]

Conclusion "
### 証明を振り返る
Fin n の要素数は n です。n = 0 も同じ式に含まれるので、空集合から始める帰納法に使えます。
"
