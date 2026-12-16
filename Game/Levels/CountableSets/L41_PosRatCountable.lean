import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 41
Title "正の有理数は可算"

Introduction "
有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

ここで示すのは `Countable TextII.PosRat` です。
"

/-- 正の有理数は可算。 -/
Statement : Countable TextII.PosRat := by
  Hint (strict := true) "正の自然数の組の可算性と全射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Function.Surjective.countable TextII.posFractionSurj`"
  exact Function.Surjective.countable TextII.posFractionSurj

NewTheorem TextII.posFractionSurj

Conclusion "
### 証明を振り返る
正の自然数の組は可算で、その組から正の有理数をすべて作れます。分数の表し方が重複しても、全射なので可算性は保たれます。
"
