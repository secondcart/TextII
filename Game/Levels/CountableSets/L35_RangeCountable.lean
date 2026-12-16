import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 35
Title "命題19.5：可算集合の像は可算"

Introduction "命題19.5：可算集合の像は可算。各段階で仮定とゴールの対応を確認しましょう。"

/-- 命題19.5：可算集合の像は可算。 -/
Statement {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  Hint "像を部分型として扱います。"
  Hint (hidden := true) "入力例：`change Countable ↥(Set.range f)`。変数名は画面に合わせてください。"
  change Countable ↥(Set.range f)
  Hint "終域を像に制限した全射を再利用します。"
  Hint (hidden := true) "入力例：`exact Function.Surjective.countable (TextII.toRangeSurjective f)`。変数名は画面に合わせてください。"
  exact Function.Surjective.countable (TextII.toRangeSurjective f)

NewTheorem Function.Surjective.countable TextII.countableFromEnumeration

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 像を部分型として扱います。 Lean：`change Countable ↥(Set.range f)`\n2. 得られた証明を現在の結論に適用する。 終域を像に制限した全射を再利用します。 Lean：`exact Function.Surjective.countable (TextII.toRangeSurjective f)`"
