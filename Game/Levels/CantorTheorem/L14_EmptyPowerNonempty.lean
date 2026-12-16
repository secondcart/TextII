import Game.Doc.CoreObjects
import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 14
Title "空集合の冪集合は空ではない"

Introduction "
空の型から出る写像も考えられます。空の型の部分集合は空集合ただ一つです。その部分集合の集まりが空かどうか考えましょう。

ここで示すのは `Nonempty (Set Empty)` です。
"

/-- 空集合の冪集合は空ではない。 -/
Statement : Nonempty (Set Empty) := by
  Hint "空集合自身が冪集合の一つの元です。"
  Hint (hidden := true) "入力例　`exact ⟨(∅ : Set Empty)⟩`"
  exact ⟨(∅ : Set Empty)⟩

NewDefinition Empty

Conclusion "
### 証明を振り返る
空集合の部分集合として空集合自身を選べます。出発点に元が一つもなくても、冪集合には少なくとも一つ元があります。
"
