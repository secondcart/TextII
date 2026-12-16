import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 29
Title "補充：終域を像に変更する"

Introduction "
同じ値をとる入力を一つにまとめ、出力を実際の像に制限します。この二つの操作がそれぞれ単射性と全射性にどう働くかを考えます。

Set.range f を型として使うと、値と像への所属証明を持つ部分型になります。
"

/-- 補充：終域を像に変更する。 -/
Statement {α β : Type*} (f : α → β) (a : α) : (TextII.toRange f a).val = f a := by
  Hint (strict := true) "部分型の第一成分は {f} {a} です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.toRange

Conclusion "
### 証明を振り返る
任意の x について f x が像に属する証人は x 自身です。したがって値を変えずに終域を像へ狭められます。
"
