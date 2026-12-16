import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 7
Title "有限集合の要素数"

Introduction "
Finset α は有限集合です。Set α とは別の型で、card は要素数を自然数で返します。同じ元を二度列挙しても一度だけ数えます。
"

/-- 有限集合の要素数。 -/
Statement : ({1, 1, 2, 3} : Finset ℕ).card = 3 := by
  Hint (strict := true) "具体的な有限集合の要素数は計算できます。確認します。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

NewDefinition Finset Finset.card

Conclusion "
### 証明を振り返る
有限集合の元を列挙するとき、同じ数を二度書いても元は増えません。異なる数は 1、2、3 の三つです。
"
