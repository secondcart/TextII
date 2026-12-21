import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 29
Title "終域を像に変更する"

Introduction "
第28問で入力をまとめました。出力の側も、実際に届いた値の集合 `Set.range f` に絞ります。`TextII.toRange f a` の値と、像に属することの証明を区別しましょう。
"

/-- 終域を像に変更する。 -/
Statement {α β : Type*} (f : α → β) (a : α) : (TextII.toRange f a).val = f a := by
  Hint "像の元を表す組のうち、`.val` が取り出すのは値と証明のどちらですか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.toRange

Conclusion "
### 証明を振り返る
任意の a について `f a` が像に属する証人は a 自身です。したがって値を変えずに終域を像へ狭められます。
"
