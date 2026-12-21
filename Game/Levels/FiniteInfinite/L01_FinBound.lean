import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 1
Title "Fin n の番号が満たす範囲"

Introduction "
n 個のものに 0 から順に番号を振ると、最後の番号はどこまで許されますか。Lean の `i : Fin n` は自然数の値 `i.val` と、範囲に収まることの証明 `i.isLt` を持ちます。
"

/-- Fin n の番号が満たす範囲。 -/
Statement (n : ℕ) (i : Fin n) : i.val < n := by
  Hint "`Fin` の範囲の証明を取り出します。"
  Hint (hidden := true) "入力例　`exact {i}.isLt`"
  exact i.isLt

Conclusion "
### 証明を振り返る
`Fin n` の元 i は自然数の値とその値が n 未満である証明を持ちます。範囲の条件は型の中にすでに用意されています。
"
