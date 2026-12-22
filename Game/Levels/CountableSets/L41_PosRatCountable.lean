import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 41
Title "正の有理数は可算"

Introduction "
1/2 と 2/4 は同じ有理数です。分数の表し方に重複があっても、第40問の結果だけで正の有理数を数えられるでしょうか。
"

/-- 正の有理数は可算。 -/
Statement : Countable TextII.PosRat := by
  Hint "正の自然数の組の可算性と全射性を利用します。"
  Hint (hidden := true) "入力例　`exact Function.Surjective.countable TextII.posFractionSurj`"
  exact Function.Surjective.countable TextII.posFractionSurj

NewTheorem TextII.posFractionSurj

Conclusion "
### 証明を振り返る
正の自然数の組は可算です。そこから正の有理数への全射があるので、`Function.Surjective.countable` によって正の有理数も可算です。
"
