import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 41
Title "演習17.9準備：像への全単射を作る"

Introduction "元の写像の単射性と像への全射性を組み合わせ、Equiv.ofBijective に渡します。"

/-- 演習17.9準備：像への全単射を作る。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  Hint "像への写像は全単射であることを確認します。"
  have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩
  Hint "全単射から Equiv を構成して証人にします。"
  exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩

NewDefinition Equiv.ofBijective
NewTheorem TextII.toRangeInjective

Conclusion "命題17.6を適用できる形になりました。"
