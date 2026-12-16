import Game.Topics.Maps

World "Maps"
Level 5
Title "有限型の要素数"

Introduction "Fin n は0から n−1 までの n 個の元を持つ型です。Finset は有限集合を表し、Fintype は型全体が有限であることを表す仕組みです。"

/-- 有限型の要素数。表示された命題を証明してください。 -/
Statement : Fintype.card (Fin 3) = 3 := by
  Hint "Fin 3 の要素数の公式で簡約します。"
  Hint (hidden := true) "入力例：`simp only [Fintype.card_fin]`。変数名は画面に合わせてください。"
  simp only [Fintype.card_fin]

NewTheorem Fintype.card_fin TextII.graphUnique
NewDefinition Fintype.card

Conclusion "Fintype.card は有限型の要素数です。\n\n### 証明の流れとLeanの対応\n1. 指定された規則で式を簡約する。 Fin 3 の要素数の公式で簡約します。 Lean：`simp only [Fintype.card_fin]`"
