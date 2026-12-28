import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 13
Title "像での等号を代表元の同値性に戻す"

Introduction "
`f` が同じ値を取る元を一つの類にまとめると、像の中での等号から何が読み取れるでしょうか。

`TextII.fiberSetoid f` の同値条件は `f a = f b` です。`TextII.toRange f a` は、値 `f a` に像に入ることの証明を添えたものです。
"

/-- 像での等号を代表元の同値性に戻す。 -/
Statement {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  Hint "`{h}` の両辺から値だけを取り出すには、`congrArg` にどの射影を渡せばよいですか。"
  Hint (hidden := true) "入力例　`exact congrArg Subtype.val {h}`"
  exact congrArg Subtype.val h

NewTheorem TextII.descendRange

Conclusion "
### 証明を振り返る
`Subtype.val` を適用すると `f a = f b` が残ります。これが `TextII.fiberSetoid f` で二元が同値になる条件です。
"
