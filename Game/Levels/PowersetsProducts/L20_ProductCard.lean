import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 20
Title "有限集合の直積の要素数"

Introduction "
A の元 m 通りのそれぞれに対して B の元 n 通りを選ぶので、直積は m × n 個です。ここから有限集合の直積は `A ×ˢ B` と書きます。`Finset.product A B` と同じ直積ですが、Mathlib の定理の表記に合わせると `rw [Finset.card_product]` で直接書き換えられます。型が `Finset (α × β)` になる点にも注意しましょう。
"

/-- 有限集合の直積の要素数。 -/
Statement {α β : Type*} (A : Finset α) (B : Finset β) : (A ×ˢ B).card = A.card * B.card := by
  Hint "直積の要素数を、二つの有限集合の要素数の積で表す Mathlib の公式を使います。"
  Hint (hidden := true) "入力例　`exact Finset.card_product {A} {B}`"
  exact Finset.card_product A B

NewDefinition Finset.product
NewTheorem Finset.card_product

Conclusion "
### 証明を振り返る
A の各元に対して、組にする B の元は B の要素数だけ選べます。第一成分が異なれば組も異なるので、全体の個数は積になります。
"
