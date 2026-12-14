import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 35
Title "命題19.5：可算集合の像は可算"

Introduction "命題19.5：可算集合の像は可算。各段階で仮定とゴールの対応を確認しましょう。"

/-- 命題19.5：可算集合の像は可算。 -/
Statement {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  Hint "像を部分型として扱います。"
  change Countable ↥(Set.range f)
  Hint "終域を像に制限した全射を再利用します。"
  exact Function.Surjective.countable (TextII.toRangeSurjective f)

NewTheorem Function.Surjective.countable TextII.countableFromEnumeration

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
