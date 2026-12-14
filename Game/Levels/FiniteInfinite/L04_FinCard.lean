import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 4
Title "Fin n の要素数"

Introduction "Fintype.card は列挙データをもとに要素数を表します。第13回で学んだ Fintype.card_fin を使います。"

/-- Fin n の要素数。 -/
Statement (n : ℕ) : Fintype.card (Fin n) = n := by
  Hint "Fin n の要素数の定理を適用します。"
  simp only [Fintype.card_fin]


Conclusion "Fin n は n 個の元を持ちます。"
