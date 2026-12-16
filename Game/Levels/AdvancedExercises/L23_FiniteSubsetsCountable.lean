import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 23
Title "演習29.3：有限部分集合全体は可算"

Introduction "有限集合の場合も可算無限集合の場合も含む証明です。"

/-- 演習29.3：有限部分集合全体は可算。 -/
Statement (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  Hint "有限集合の可算性を局所的に登録します。"
  Hint (hidden := true) "入力例：`letI : Countable (Finset α) := TextII.reviewFinsetCountable α`。変数名は画面に合わせてください。"
  letI : Countable (Finset α) := TextII.reviewFinsetCountable α
  Hint "可算型への単射を利用して結論を得ます。"
  Hint (hidden := true) "入力例：`exact (TextII.finiteSubsetToFinsetInj α).countable`。変数名は画面に合わせてください。"
  exact (TextII.finiteSubsetToFinsetInj α).countable

NewTheorem TextII.finiteSubsetToFinsetInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 有限集合の可算性を局所的に登録します。 Lean：`letI : Countable (Finset α) := TextII.reviewFinsetCountable α`\n2. 得られた証明を現在の結論に適用する。 可算型への単射を利用して結論を得ます。 Lean：`exact (TextII.finiteSubsetToFinsetInj α).countable`"
