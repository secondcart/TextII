import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 43
Title "有理数全体は可算"

Introduction "
有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

ここで示すのは `Countable ℚ` です。
"

/-- 有理数全体は可算。 -/
Statement : Countable ℚ := by
  Hint (strict := true) "整数と正の自然数の直積からの全射を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Function.Surjective.countable TextII.fractionSurj`"
  exact Function.Surjective.countable TextII.fractionSurj

NewTheorem TextII.fractionSurj

Conclusion "
### 証明を振り返る
整数と正の自然数の組を列挙し、それぞれを分数にすれば有理数全体を尽くせます。同じ有理数が何回現れても構いません。
"
