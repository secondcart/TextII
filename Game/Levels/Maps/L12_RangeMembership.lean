import Game.Topics.Maps

World "Maps"
Level 12
Title "像への所属を存在量化で読む"

Introduction "
二つの写像を比較するときは同一の入力を、値域を調べるときは与えられた出力を出発点にします。

終域は型 β 全体ですが、像は実際に値として現れる元の集合です。
"

/-- 像への所属を存在量化で読む。 -/
Statement {α β : Type*} (f : α → β) (y : β) : y ∈ Set.range f ↔ ∃ x, f x = y := by
  Hint (strict := true) "Set.range の定義そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition Set.range

Conclusion "
### 証明を振り返る
y が像に入るとは、出力が y となる入力が少なくとも一つあることです。入力が何通りあるかは問われません。
"
