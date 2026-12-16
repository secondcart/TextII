import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 1
Title "Fin n の元に含まれる範囲の証明"

Introduction "
番号は1から n、Leanの Fin n は0から n-1です。i.val は自然数、i.isLt は i.val < n の証明です。
"

/-- Fin n の元に含まれる範囲の証明。 -/
Statement (n : ℕ) (i : Fin n) : i.val < n := by
  Hint (strict := true) "Fin の範囲の証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {i}.isLt`"
  exact i.isLt

Conclusion "
### 証明を振り返る
Fin n の元 i は自然数の値とその値が n 未満である証明を持ちます。範囲の条件は型の中にすでに用意されています。
"
