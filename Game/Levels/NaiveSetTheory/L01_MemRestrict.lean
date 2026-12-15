import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 1
Title "限定された集合形成：所属条件"

Introduction "既にある集合 A の中から条件 P を満たす元だけを集めます。所属条件は A への所属と P の連言です。"

/-- 限定された集合形成：所属条件。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  Hint "定義を展開すると同値の両辺は同じ命題になります。"
  rfl

NewDefinition TextII.restrictSet

Conclusion "条件による部分集合の形成では、調べる範囲が A に限定されています。"
