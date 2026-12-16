import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 31
Title "補充：商型から像への写像の値"

Introduction "
同じ値をとる入力を一つにまとめ、出力を実際の像に制限します。この二つの操作がそれぞれ単射性と全射性にどう働くかを考えます。

先ほどの代表元によらない証明を使って quotientToRange を定義しました。
"

/-- 補充：商型から像への写像の値。 -/
Statement {α β : Type*} (f : α → β) (a : α) : TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a := by
  Hint (strict := true) "商型の計算規則を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.quotientToRange
NewTheorem TextII.toRangeRespect

Conclusion "
### 証明を振り返る
x の同値類を像へ送ると、その値は f x です。この計算式を使うと、商上の単射性と全射性を元の写像の言葉で調べられます。
"
