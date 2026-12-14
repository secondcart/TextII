import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 29
Title "補充：終域を像に変更する"

Introduction "Set.range f を型として使うと、値と像への所属証明を持つ部分型になります。"

/-- 補充：終域を像に変更する。 -/
Statement {α β : Type*} (f : α → β) (a : α) : (TextII.toRange f a).val = f a := by
  Hint "部分型の第一成分は f a です。"
  rfl

NewDefinition TextII.toRange

Conclusion "像を集合としてだけでなく型としても扱えます。"
