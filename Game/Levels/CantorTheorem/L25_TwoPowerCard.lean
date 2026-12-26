import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 25
Title "Bool の部分集合を数える"

Introduction "
`false` を含めるかどうかを決めたあと、`true` については何通りの選び方が残りますか。

有限型の部分集合の個数を表す公式 `Fintype.card_set` を、第24問の結果と組み合わせます。
"

/-- Bool の部分集合を数える。 -/
Statement : Fintype.card (Set Bool) = 4 := by
  Hint "部分集合の個数を 2 のべき乗で表して、指数を第24問の要素数に書き換えてから計算しましょう。"
  Hint (hidden := true) "入力例　`norm_num [Fintype.card_set, TextII.cantorTwoCard]`"
  norm_num [Fintype.card_set, TextII.cantorTwoCard]

NewTheorem Fintype.card_set TextII.cantorTwoCard

Conclusion "
### 証明を振り返る
どちらも選ばない `∅`、一方だけの `{false}` と `{true}`、両方の `{false, true}` で、ちょうど `2 ^ 2 = 4` 通りです。二つの入力だけではこの四つに届きません。
"
