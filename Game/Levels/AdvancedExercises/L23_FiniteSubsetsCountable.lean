import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 23
Title "有限部分集合全体は可算"

Introduction "
有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

有限集合の場合も可算無限集合の場合も含む証明です。
"

/-- 有限部分集合全体は可算。 -/
Statement (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  Hint (strict := true) "有限集合の可算性を局所的に登録します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable (Finset {α}) := TextII.reviewFinsetCountable {α}`"
  letI : Countable (Finset α) := TextII.reviewFinsetCountable α
  Hint (strict := true) "可算型への単射を利用して結論を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact (TextII.finiteSubsetToFinsetInj {α}).countable`"
  exact (TextII.finiteSubsetToFinsetInj α).countable

NewTheorem TextII.finiteSubsetToFinsetInj

Conclusion "
### 紙の証明
可算な型の有限列全体は可算である。順番と重複を忘れればすべての有限集合が得られるので、その全体も可算である。有限部分集合をこの有限集合の型へ単射で送れるから、有限部分集合全体も可算である。
"
