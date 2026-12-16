import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 41
Title "演習17.9準備：像への全単射を作る"

Introduction "元の写像の単射性と像への全射性を組み合わせ、Equiv.ofBijective に渡します。"

/-- 演習17.9準備：像への全単射を作る。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  Hint (strict := true) "像への写像は全単射であることを確認します。"
  Hint (hidden := true) "入力例：`have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩`。変数名は画面に合わせてください。"
  have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩
  Hint "全単射から Equiv を構成して証人にします。"
  Hint (hidden := true) "入力例：`exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩`。変数名は画面に合わせてください。"
  exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩

NewDefinition Equiv.ofBijective
NewTheorem TextII.toRangeInjective

Conclusion "命題17.6を適用できる形になりました。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 像への写像は全単射であることを確認します。 Lean：`have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩`\n2. 得られた証明を現在の結論に適用する。 全単射から Equiv を構成して証人にします。 Lean：`exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩`"
