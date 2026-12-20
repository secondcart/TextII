import Game.Doc.CoreObjects
import Game.Topics.Maps

World "Maps"
Level 5
Title "有限型の要素数"

Introduction "
写像の個数を調べる準備に、まず入力の候補を数えましょう。`Fin n` は n 未満の自然数の型です。`Finset` が有限集合を表すのに対し、`Fintype.card` では有限な型全体の元を数えます。
"

/-- 有限型の要素数。 -/
Statement : Fintype.card (Fin 3) = 3 := by
  Hint "`Fin 3` の要素数の公式で簡約します。"
  Hint (hidden := true) "入力例　`simp only [Fintype.card_fin]`"
  simp only [Fintype.card_fin]

NewTheorem Fintype.card_fin TextII.graphUnique
NewDefinition Fintype.card Fin Fintype

Conclusion "
### 証明を振り返る
`Fin n` の元は 0 以上 n 未満の自然数です。0 から数え始めるため、上端の n を含めずにちょうど n 個になります。
"
