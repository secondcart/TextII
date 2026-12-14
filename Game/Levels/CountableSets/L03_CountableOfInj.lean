import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 3
Title "命題19.2：単射による可算性"

Introduction "命題19.2：単射による可算性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 命題19.2：単射による可算性。 -/
Statement {α β : Type*} [Countable β] (f : α → β) (hf : Function.Injective f) : Countable α := by
  Hint "βから自然数への単射を取り出します。"
  rcases Countable.exists_injective_nat β with ⟨g, hg⟩
  Hint "自然数への単射の存在を示します。"
  apply (countable_iff_exists_injective α).mpr
  Hint "二つの単射を合成します。"
  refine ⟨g ∘ f, ?_⟩
  Hint "第16回の合成の単射性を利用します。"
  exact TextII.compInjective f g hf hg

NewTheorem Countable.exists_injective_nat

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
