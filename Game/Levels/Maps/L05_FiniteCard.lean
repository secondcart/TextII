import Game.Doc.CoreObjects
import Game.Topics.Maps

World "Maps"
Level 5
Title "有限型の要素数"

Introduction "
`Fin n` は0から n−1 までの n 個の元を持つ型です。`Finset` は有限集合を表し、`Fintype` は型全体が有限であることを表す仕組みです。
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
