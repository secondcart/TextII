import Game.Topics.Maps

World "Maps"
Level 6
Title "有限型間の写像の個数"

Introduction "
入力 m 個それぞれに n 個の出力を独立に選べるので、写像は n^m 個です。今回は既存定理を使います。
"

/-- 有限型間の写像の個数。 -/
Statement (m n : ℕ) : Fintype.card (Fin m → Fin n) = n ^ m := by
  Hint (strict := true) "写像の数の公式と有限型の要素数の公式を用いて簡約します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Fintype.card_fun, Fintype.card_fin]`"
  simp only [Fintype.card_fun, Fintype.card_fin]

NewTheorem Fintype.card_fun

Conclusion "
### 証明を振り返る
各入力について出力を独立に選べます。入力が m 個、出力候補が n 個なら、写像の数は n を m 回掛けた nᵐ 個です。
"
