import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 26
Title "Schröder–Bernsteinの定理"

Introduction "
構成した写像の単射性と全射性を組み合わせます。既存の Schröder–Bernstein の定理を使わず、集合族から証明しました。
"

/-- Schröder–Bernsteinの定理。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  Hint (strict := true) "構成した写像を証人にして単射性と全射性を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨TextII.sbMap {f} {g}, ?_, ?_⟩`"
  refine ⟨TextII.sbMap f g, ?_, ?_⟩
  Hint (strict := true) "証明済みの単射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sbInjective {f} {g} {hf}`"
  exact TextII.sbInjective f g hf
  Hint (strict := true) "証明済みの全射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sbSurjective {f} {g} {hg}`"
  exact TextII.sbSurjective f g hg

NewTheorem TextII.sbSurjective

Conclusion "
### 紙の証明
g の像から外れた点を出発点とし、g ∘ f を繰り返して到達できる点では f を使う。残りでは g の原像を選ぶ。前者と後者で出力が衝突せず、どの出力にも原像があることを既に示した。よってこの写像は全単射である。
"
