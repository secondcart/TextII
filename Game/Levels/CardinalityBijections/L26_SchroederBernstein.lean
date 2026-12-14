import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 26
Title "定理18.3：Schröder–Bernsteinの定理"

Introduction "構成した写像の単射性と全射性を組み合わせます。既存の Schröder–Bernstein の定理を使わず、集合族から証明しました。"

/-- 定理18.3：Schröder–Bernsteinの定理。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  Hint "構成した写像を証人にして単射性と全射性を分けます。"
  refine ⟨TextII.sbMap f g, ?_, ?_⟩
  Hint "証明済みの単射性を使います。"
  exact TextII.sbInjective f g hf
  Hint "証明済みの全射性を使います。"
  exact TextII.sbSurjective f g hg

NewTheorem TextII.sbSurjective

Conclusion "ここで証明した内容を次の問題でも利用します。"
