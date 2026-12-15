import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 2
Title "限定して作った集合は元の集合の部分集合"

Introduction "限定して作った集合は元の集合の部分集合。仮定と目標の意味を一つずつ確かめましょう。"

/-- 限定して作った集合は元の集合の部分集合。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  Hint "部分集合の任意の元 x と所属の証明 hx を取ります。"
  intro x hx
  Hint "所属の定義を連言として展開します。"
  change x ∈ A ∧ P x at hx
  Hint "連言の第一成分が元の集合への所属です。"
  exact hx.1


Conclusion "限定して作った集合は元の集合の部分集合を証明できました。"
