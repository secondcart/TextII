import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 37
Title "加法同型関係の対称性"

Introduction "加法同型関係の対称性。定義と既習の定理を一つずつ使いましょう。"

/-- 加法同型関係の対称性。 -/
Statement {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  Hint "加法同型を一つ取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "逆写像も加法同型です。"
  Hint (hidden := true) "入力例：`exact ⟨e.symm⟩`。変数名は画面に合わせてください。"
  exact ⟨e.symm⟩

NewTheorem TextII.addIsoRefl

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 加法同型を一つ取り出します。 Lean：`rcases h with ⟨e⟩`\n2. 得られた証明を現在の結論に適用する。 逆写像も加法同型です。 Lean：`exact ⟨e.symm⟩`"
