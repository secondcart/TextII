import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 1
Title "冪集合の定義"

Introduction "A の冪集合の元は A の部分集合です。A : Set α ならば冪集合の型は Set (Set α) です。"

/-- 冪集合の定義。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  Hint "両側は定義上同じ命題です。 で同値を証明します。"
  Hint (hidden := true) "両側は定義上同じ命題です。`rfl` で同値を証明します。"
  rfl

NewDefinition Set.powerset

Conclusion "集合への所属が、集合どうしの包含に変わりました。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Lean：`rfl`"
