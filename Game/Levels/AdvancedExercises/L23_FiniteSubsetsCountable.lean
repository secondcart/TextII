import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 23
Title "演習29.3：有限部分集合全体は可算"

Introduction "有限集合の場合も可算無限集合の場合も含む証明です。"

/-- 演習29.3：有限部分集合全体は可算。 -/
Statement (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  Hint "有限集合の可算性を局所的に登録します。"
  letI : Countable (Finset α) := TextII.reviewFinsetCountable α
  Hint "可算型への単射を利用して結論を得ます。"
  exact (TextII.finiteSubsetToFinsetInj α).countable

NewTheorem TextII.finiteSubsetToFinsetInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
