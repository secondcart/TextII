import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 38
Title "加法同型関係の推移性"

Introduction "加法同型関係の推移性。定義と既習の定理を一つずつ使いましょう。"

/-- 加法同型関係の推移性。 -/
Statement {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  Hint "第一の加法同型を取り出します。"
  Hint (hidden := true) "入力例：`rcases h₁ with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h₁ with ⟨e⟩
  Hint "第二の加法同型を取り出します。"
  Hint (hidden := true) "入力例：`rcases h₂ with ⟨f⟩`。変数名は画面に合わせてください。"
  rcases h₂ with ⟨f⟩
  Hint "eを先に、fを後に適用する合成です。"
  Hint (hidden := true) "入力例：`exact ⟨e.trans f⟩`。変数名は画面に合わせてください。"
  exact ⟨e.trans f⟩

NewTheorem TextII.addIsoSymm

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 第一の加法同型を取り出します。 Lean：`rcases h₁ with ⟨e⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 第二の加法同型を取り出します。 Lean：`rcases h₂ with ⟨f⟩`\n3. 得られた証明を現在の結論に適用する。 eを先に、fを後に適用する合成です。 Lean：`exact ⟨e.trans f⟩`"
