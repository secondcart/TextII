import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 4
Title "全単射同士の合成"

Introduction "既に証明した二つの命題を組み合わせます。"

/-- 全単射同士の合成。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Bijective f) (hg : Function.Bijective g) : Function.Bijective (g ∘ f) := by
  Hint "単射性と全射性を分けます。"
  constructor
  Hint "両方の単射性を前の定理に渡します。"
  exact TextII.compInjective f g hf.1 hg.1
  Hint "両方の全射性を前の定理に渡します。"
  exact TextII.compSurjective f g hf.2 hg.2

NewTheorem TextII.compSurjective

Conclusion "証明済みの定理の再利用です。"
