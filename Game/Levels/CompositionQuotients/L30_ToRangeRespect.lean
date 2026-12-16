import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 30
Title "補充：像への写像は代表元によらない"

Introduction "同じ出力を取る二元から、部分型の元としての等号を証明します。"

/-- 補充：像への写像は代表元によらない。 -/
Statement {α β : Type*} (f : α → β) (a b : α) (h : (TextII.fiberSetoid f).r a b) : TextII.toRange f a = TextII.toRange f b := by
  Hint "Subtype.ext で値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "h は定義上、必要な値の等号です。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h


Conclusion "商型から像への写像を定義する条件が得られました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 Subtype.ext で値の等号に帰着します。 Lean：`apply Subtype.ext`\n2. 得られた証明を現在の結論に適用する。 h は定義上、必要な値の等号です。 Lean：`exact h`"
