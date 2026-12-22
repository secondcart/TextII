import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 43
Title "有理数全体は可算"

Introduction "
第42問では分子と分母の型が異なります。整数と正の自然数の組を数えられることから、どの型の可算性が従いますか。
"

/-- 有理数全体は可算。 -/
Statement : Countable ℚ := by
  Hint "整数と正の自然数の直積からの全射を利用します。"
  Hint (hidden := true) "入力例　`exact Function.Surjective.countable TextII.fractionSurj`"
  exact Function.Surjective.countable TextII.fractionSurj

NewTheorem TextII.fractionSurj

Conclusion "
### 証明を振り返る
整数も正の自然数も可算なので、その直積は可算です。`TextII.fractionSurj` が有理数全体への全射を与えるため、有理数は可算です。負の有理数も 0 も含みます。
"
