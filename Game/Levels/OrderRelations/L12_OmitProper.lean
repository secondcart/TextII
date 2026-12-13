import Game.Topics.OrderRelations

World "OrderRelations"
Level 12
Title "一点を除いた集合は真部分集合"

Introduction "真部分集合全体 properSets X を定義します。元 a を一つ除けば真部分集合になります。"

/-- 一点を除いた集合は真部分集合。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : X \ {a} ∈ TextII.properSets X := by
  Hint "真部分集合の定義を展開します。"
  change (X \ {a}) ⊆ X ∧ (X \ {a}) ≠ X
  Hint "包含と非等号を分けます。"
  constructor
  Hint "差集合の元 x を取ります。"
  intro x hx
  Hint "差集合の定義の第一条件が X への所属です。"
  exact hx.1
  Hint "差集合が X 自身に等しいと仮定します。"
  intro heq
  Hint "a の所属を差集合への所属に書き換えます。"
  rw [← heq] at ha
  Hint "a が自分の一点集合に属するので矛盾です。"
  exact ha.2 (Set.mem_singleton_iff.mpr rfl)

NewDefinition TextII.properSets
NewTheorem TextII.maximalGreatest

Conclusion "a が X に属していたことが非等号の根拠です。"
