import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 15
Title "分割の準備：同値類で全体を覆う"

Introduction "任意の x を含む同値類を一つ選びます。classes R は集合を元とする集合です。"

/-- 分割の準備：同値類で全体を覆う。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (x : α) : ∃ S ∈ TextII.classes R, x ∈ S := by
  Hint "x を代表元とする同値類を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.eqClass R x, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.eqClass R x, ?_, ?_⟩
  Hint "選んだ集合が同値類全体の集合に属することを示します。"
  Hint (hidden := true) "入力例：`exact ⟨x, rfl⟩`。変数名は画面に合わせてください。"
  exact ⟨x, rfl⟩
  Hint "反射性より x は選んだ集合に属します。"
  Hint (hidden := true) "入力例：`exact h.refl x`。変数名は画面に合わせてください。"
  exact h.refl x


Conclusion "分割の第三条件を証明しました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 x を代表元とする同値類を選びます。 Lean：`refine ⟨TextII.eqClass R x, ?_, ?_⟩`\n2. 得られた証明を現在の結論に適用する。 選んだ集合が同値類全体の集合に属することを示します。 Lean：`exact ⟨x, rfl⟩`\n3. 得られた証明を現在の結論に適用する。 反射性より x は選んだ集合に属します。 Lean：`exact h.refl x`"
