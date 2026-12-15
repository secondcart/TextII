import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 36
Title "加法同型関係の反射性"

Introduction "加法同型関係の反射性。定義と既習の定理を一つずつ使いましょう。"

/-- 加法同型関係の反射性。 -/
Statement (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  Hint "恒等写像は加法同型です。"
  exact ⟨AddEquiv.refl α⟩

NewDefinition TextII.AddIsoExists
NewTheorem TextII.sameSizeNotOrder AddEquiv.refl

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
