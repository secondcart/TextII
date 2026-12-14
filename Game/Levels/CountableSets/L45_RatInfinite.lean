import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 45
Title "定理19.6：有理数は可算無限"

Introduction "定理19.6：有理数は可算無限。各段階で仮定とゴールの対応を確認しましょう。"

/-- 定理19.6：有理数は可算無限。 -/
Statement : TextII.CountablyInfinite ℚ := by
  Hint "証明済みの可算性を局所型クラスとして利用します。"
  letI : Countable ℚ := TextII.rationalsCountable
  Hint "有理数から自然数への単射を得ます。"
  rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩
  Hint "二方向の単射から全単射を得ます。"
  rcases TextII.schroederBernstein (fun n : ℕ => (n : ℚ)) f TextII.natRatInj hf with ⟨g, hg⟩
  Hint "可算無限性を結論づけます。"
  exact ⟨Equiv.ofBijective g hg⟩

NewTheorem TextII.natRatInj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
