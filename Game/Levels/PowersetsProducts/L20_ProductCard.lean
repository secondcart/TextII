import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 20
Title "有限集合の直積の要素数"

Introduction "
A の元 m 通りのそれぞれに対して B の元 n 通りを選ぶので、直積は m*n 個です。Finset.product と Finset.card を使います。
"

/-- 有限集合の直積の要素数。 -/
Statement {α β : Type*} (A : Finset α) (B : Finset β) : (A.product B).card = A.card * B.card := by
  Hint (strict := true) "必要な仮定をそろえて使えば、結論が目標と一致します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Finset.card_product {A} {B}`"
  exact Finset.card_product A B

NewDefinition Finset.product
NewTheorem Finset.card_product

Conclusion "
### 証明を振り返る
A の各元に対して、組にする B の元は B の要素数だけ選べます。第一成分が異なれば組も異なるので、全体の個数は積になります。
"
