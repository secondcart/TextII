import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 23
Title "法4から法2への写像は全射"

Introduction "
整数から法2の商型への商写像は全射です。この事実を descendSurjective に渡します。
"

/-- 法4から法2への写像は全射。 -/
Statement : Function.Surjective TextII.mod4To2 := by
  Hint (strict := true) "商写像を通る写像の全射性の定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.descendSurjective (TextII.modSetoid 4) (TextII.qmod 2) TextII.mod4To2Respect`"
  apply TextII.descendSurjective (TextII.modSetoid 4) (TextII.qmod 2) TextII.mod4To2Respect
  Hint (strict := true) "法2の商写像の全射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.projectionSurjective (TextII.modSetoid 2)`"
  exact TextII.projectionSurjective (TextII.modSetoid 2)

Conclusion "
### 証明を振り返る
法 2 の任意の類に対し、代表元をそのまま使って法 4 の類を作れます。これを写すと指定された法 2 の類に戻ります。
"
