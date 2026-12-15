import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 37
Title "加法同型関係の対称性"

Introduction "加法同型関係の対称性。定義と既習の定理を一つずつ使いましょう。"

/-- 加法同型関係の対称性。 -/
Statement {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  Hint "加法同型を一つ取り出します。"
  rcases h with ⟨e⟩
  Hint "逆写像も加法同型です。"
  exact ⟨e.symm⟩

NewTheorem TextII.addIsoRefl

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
