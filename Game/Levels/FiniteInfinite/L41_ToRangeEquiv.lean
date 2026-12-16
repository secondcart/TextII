import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 41
Title "像への全単射を作る"

Introduction "
元の写像の単射性と像への全射性を組み合わせ、Equiv.ofBijective に渡します。
"

/-- 像への全単射を作る。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  Hint (strict := true) "像への写像は全単射であることを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : Function.Bijective (TextII.toRange {f}) := ⟨TextII.toRangeInjective {f} {hf}, TextII.toRangeSurjective {f}⟩`"
  have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩
  Hint (strict := true) "全単射から Equiv を構成して証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨Equiv.ofBijective (TextII.toRange {f}) {hb}⟩`"
  exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩

NewDefinition Equiv.ofBijective
NewTheorem TextII.toRangeInjective

Conclusion "
### 紙の証明
終域を像に絞ると、像の定義からどの元にも原像がある。元の写像は単射で、この性質は終域を絞っても保たれる。よってこの写像は定義域から像への全単射となる。
"
