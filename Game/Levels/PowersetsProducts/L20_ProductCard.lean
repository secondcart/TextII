import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 20
Title "有限集合の直積の要素数"

Introduction "A の元 m 通りのそれぞれに対して B の元 n 通りを選ぶので、直積は m*n 個です。Finset.product と Finset.card を使います。"

/-- 有限集合の直積の要素数。表示された命題を証明してください。 -/
Statement {α β : Type*} (A : Finset α) (B : Finset β) : (A.product B).card = A.card * B.card := by
  Hint "Mathlib の  が直積の要素数の公式です。"
  Hint (hidden := true) "Mathlib の `Finset.card_product A B` が直積の要素数の公式です。"
  exact Finset.card_product A B

NewDefinition Finset.product
NewTheorem Finset.card_product

Conclusion "冪集合は部分集合を数え、直積は順序対を数えます。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 Lean：`exact Finset.card_product A B`"
