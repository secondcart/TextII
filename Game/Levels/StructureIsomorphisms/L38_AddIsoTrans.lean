import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 38
Title "加法同型関係の推移性"

Introduction "加法同型関係の推移性。定義と既習の定理を一つずつ使いましょう。"

/-- 加法同型関係の推移性。 -/
Statement {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  Hint "第一の加法同型を取り出します。"
  rcases h₁ with ⟨e⟩
  Hint "第二の加法同型を取り出します。"
  rcases h₂ with ⟨f⟩
  Hint "eを先に、fを後に適用する合成です。"
  exact ⟨e.trans f⟩

NewTheorem TextII.addIsoSymm

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
