import Game.Topics.Maps

World "Maps"
Level 6
Title "有限型間の写像の個数"

Introduction "
`Fin m` の各入力に `Fin n` の元を一つずつ割り当てます。ある入力に選んだ出力を、別の入力でも選べるでしょうか。入力の個数と出力の候補数のどちらが指数になるかに注目してください。
"

/-- 有限型間の写像の個数。 -/
Statement (m n : ℕ) : Fintype.card (Fin m → Fin n) = n ^ m := by
  Hint "まず写像全体を数える公式を使い、次に定義域と終域の個数をそれぞれ書き換えます。"
  Hint (hidden := true) "入力例　`simp only [Fintype.card_fun, Fintype.card_fin]`"
  simp only [Fintype.card_fun, Fintype.card_fin]

NewTheorem Fintype.card_fun

Conclusion "
### 証明を振り返る
各入力について出力を独立に選べます。入力が m 個、出力候補が n 個なら、写像の数は n を m 回掛けた nᵐ 個です。
"
