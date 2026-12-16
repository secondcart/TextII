import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 26
Title "定理18.3：Schröder–Bernsteinの定理"

Introduction "構成した写像の単射性と全射性を組み合わせます。既存の Schröder–Bernstein の定理を使わず、集合族から証明しました。"

/-- 定理18.3：Schröder–Bernsteinの定理。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  Hint "構成した写像を証人にして単射性と全射性を分けます。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.sbMap f g, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.sbMap f g, ?_, ?_⟩
  Hint "証明済みの単射性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.sbInjective f g hf`。変数名は画面に合わせてください。"
  exact TextII.sbInjective f g hf
  Hint "証明済みの全射性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.sbSurjective f g hg`。変数名は画面に合わせてください。"
  exact TextII.sbSurjective f g hg

NewTheorem TextII.sbSurjective

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 構成した写像を証人にして単射性と全射性を分けます。 Lean：`refine ⟨TextII.sbMap f g, ?_, ?_⟩`\n2. 得られた証明を現在の結論に適用する。 証明済みの単射性を使います。 Lean：`exact TextII.sbInjective f g hf`\n3. 得られた証明を現在の結論に適用する。 証明済みの全射性を使います。 Lean：`exact TextII.sbSurjective f g hg`"
