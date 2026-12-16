import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 30
Title "補充：像への写像は代表元によらない"

Introduction "
同じ値をとる入力を一つにまとめ、出力を実際の像に制限します。この二つの操作がそれぞれ単射性と全射性にどう働くかを考えます。

同じ出力を取る二元から、部分型の元としての等号を証明します。
"

/-- 補充：像への写像は代表元によらない。 -/
Statement {α β : Type*} (f : α → β) (a b : α) (h : (TextII.fiberSetoid f).r a b) : TextII.toRange f a = TextII.toRange f b := by
  Hint (strict := true) "Subtype.ext で値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "{h} は定義上、必要な値の等号です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

Conclusion "
### 証明を振り返る
同値な二元の出力は定義により等しくなります。像への所属の証明が違っても、値が一致すれば像の元として同じです。
"
