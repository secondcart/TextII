import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 21
Title "有限集合への変換で元の集合を復元する"

Introduction "変換で所属情報が失われないことを確認します。"

/-- 有限集合への変換で元の集合を復元する。 -/
Statement {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  Hint "有限集合への変換の定義を展開します。"
  change (S.property.toFinset : Set α) = S.val
  Hint "往復変換の既存定理を適用します。"
  exact Set.Finite.coe_toFinset S.property

NewDefinition TextII.FiniteSubsets TextII.finiteSubsetToFinset
NewTheorem TextII.reviewFinsetCountable Set.Finite.coe_toFinset

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
