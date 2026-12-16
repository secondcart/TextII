import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 4
Title "Fin n の要素数"

Introduction "Fintype.card は列挙データをもとに要素数を表します。第13回で学んだ Fintype.card_fin を使います。"

/-- Fin n の要素数。 -/
Statement (n : ℕ) : Fintype.card (Fin n) = n := by
  Hint "Fin n の要素数の定理を適用します。"
  Hint (hidden := true) "入力例：`simp only [Fintype.card_fin]`。変数名は画面に合わせてください。"
  simp only [Fintype.card_fin]


Conclusion "Fin n は n 個の元を持ちます。\n\n### 証明の流れとLeanの対応\n1. 指定された規則で式を簡約する。 Fin n の要素数の定理を適用します。 Lean：`simp only [Fintype.card_fin]`"
