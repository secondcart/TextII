import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 36
Title "加法同型関係の反射性"

Introduction "加法同型関係の反射性。定義と既習の定理を一つずつ使いましょう。"

/-- 加法同型関係の反射性。 -/
Statement (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  Hint "恒等写像は加法同型です。"
  Hint (hidden := true) "入力例：`exact ⟨AddEquiv.refl α⟩`。変数名は画面に合わせてください。"
  exact ⟨AddEquiv.refl α⟩

NewDefinition TextII.AddIsoExists
NewTheorem TextII.sameSizeNotOrder AddEquiv.refl

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 恒等写像は加法同型です。 Lean：`exact ⟨AddEquiv.refl α⟩`"
