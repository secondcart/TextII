import Game.Topics.SetOperations

World "SetOperations"
Level 1
Title "和集合の定義"

Introduction "和集合は少なくとも一方に属する元の集合です。両方に属する場合も含みます。Leanでは所属条件と右辺の選言は定義上同じです。"

/-- 和集合の定義。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  Hint "定義上同じ命題の同値は  で証明できます。"
  Hint (hidden := true) "定義上同じ命題の同値は `rfl` で証明できます。"
  rfl

Conclusion "和集合は選言に対応します。rfl は等号だけでなく、定義上同じ命題の同値にも使えます。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Lean：`rfl`"
