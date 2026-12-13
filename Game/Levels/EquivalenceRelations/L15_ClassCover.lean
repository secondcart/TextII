import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 15
Title "分割の準備：同値類で全体を覆う"

Introduction "任意の x を含む同値類を一つ選びます。classes R は集合を元とする集合です。"

/-- 分割の準備：同値類で全体を覆う。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (x : α) : ∃ S ∈ TextII.classes R, x ∈ S := by
  Hint "x を代表元とする同値類を選びます。"
  refine ⟨TextII.eqClass R x, ?_, ?_⟩
  Hint "選んだ集合が同値類全体の集合に属することを示します。"
  exact ⟨x, rfl⟩
  Hint "反射性より x は選んだ集合に属します。"
  exact h.refl x


Conclusion "分割の第三条件を証明しました。"
