import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 23
Title "法4から法2への写像は全射"

Introduction "整数から法2の商型への商写像は全射です。この事実を descendSurjective に渡します。"

/-- 法4から法2への写像は全射。 -/
Statement : Function.Surjective TextII.mod4To2 := by
  Hint "商写像を通る写像の全射性の定理を使います。"
  Hint (hidden := true) "入力例：`apply TextII.descendSurjective (TextII.modSetoid 4) (TextII.qmod 2) TextII.mod4To2Respect`。変数名は画面に合わせてください。"
  apply TextII.descendSurjective (TextII.modSetoid 4) (TextII.qmod 2) TextII.mod4To2Respect
  Hint "法2の商写像の全射性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.projectionSurjective (TextII.modSetoid 2)`。変数名は画面に合わせてください。"
  exact TextII.projectionSurjective (TextII.modSetoid 2)


Conclusion "一般定理を合同類の具体例に適用しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 商写像を通る写像の全射性の定理を使います。 Lean：`apply TextII.descendSurjective (TextII.modSetoid 4) (TextII.qmod 2) TextII.mod4To2Respect`\n2. 得られた証明を現在の結論に適用する。 法2の商写像の全射性を使います。 Lean：`exact TextII.projectionSurjective (TextII.modSetoid 2)`"
