import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 20
Title "可算型から作る Finset 全体は可算"

Introduction "
第19問の可算性は、第18問の写像で異なるリストが同じ集合に移っても保たれるでしょうか。
"

/-- 可算型から作る Finset 全体は可算。 -/
Statement (α : Type*) [Countable α] : Countable (Finset α) := by
  Hint (strict := true) "`letI` で `List {α}` の可算性をこの証明の中で使えるようにします。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable (List {α}) := TextII.reviewListCountable {α}`"
  letI : Countable (List α) := TextII.reviewListCountable α
  Hint "可算な型からの全射には `.countable` を使えます。第18問の写像の終域を確認しましょう。"
  Hint (hidden := true) "入力例　`exact (TextII.listToFiniteSetSurj {α}).countable`"
  exact (TextII.listToFiniteSetSurj α).countable

NewTheorem TextII.reviewListCountable

Conclusion "
### 証明を振り返る
どの有限集合にも、もとになるリストが少なくとも一つあります。可算なリストをすべて変換すれば、同じ有限集合が何度現れても漏れはありません。
"
