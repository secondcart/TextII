import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 21
Title "有限集合への変換で元の集合を復元する"

Introduction "
有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

変換で所属情報が失われないことを確認します。
"

/-- 有限集合への変換で元の集合を復元する。 -/
Statement {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  Hint (strict := true) "往復変換の既存定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.Finite.coe_toFinset {S}.property`"
  exact Set.Finite.coe_toFinset S.property

NewDefinition TextII.FiniteSubsets TextII.finiteSubsetToFinset
NewTheorem TextII.reviewFinsetCountable Set.Finite.coe_toFinset

Conclusion "
### 証明を振り返る
有限部分集合を有限集合のデータに直し、再び集合として読んでも、各元の所属は変わりません。外延性からもとの集合が復元されます。
"
