import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 13
Title "分割の準備：各同値類は空でない"

Introduction "classes R は同値類全体の集合です。S がその元なら、ある a の同値類として表せます。"

/-- 分割の準備：各同値類は空でない。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  Hint "S が a の同値類であるという等号を取り出します。"
  rcases hS with ⟨a, heq⟩
  Hint "S をその同値類に置き換えます。"
  subst S
  Hint "a 自身を存在命題の証人として与えます。"
  exact ⟨a, h.refl a⟩

NewDefinition TextII.classes

Conclusion "分割の第一条件を証明しました。"
