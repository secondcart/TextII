import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 20
Title "可算型の有限集合全体は可算"

Introduction "
有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

有限列と有限集合では重複や順番の扱いが違います。
"

/-- 可算型の有限集合全体は可算。 -/
Statement (α : Type*) [Countable α] : Countable (Finset α) := by
  Hint (strict := true) "有限列の可算性を型クラスとして利用します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable (List {α}) := TextII.reviewListCountable {α}`"
  letI : Countable (List α) := TextII.reviewListCountable α
  Hint (strict := true) "可算型からの全射によって終域の可算性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact (TextII.listToFiniteSetSurj {α}).countable`"
  exact (TextII.listToFiniteSetSurj α).countable

NewTheorem TextII.reviewListCountable

Conclusion "
### 証明を振り返る
可算な有限列の全体から、順序や重複を忘れてすべての有限集合を得られます。全射の像は可算なので、有限集合の全体も可算です。
"
