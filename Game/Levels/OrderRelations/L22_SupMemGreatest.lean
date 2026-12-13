import Game.Topics.OrderRelations

World "OrderRelations"
Level 22
Title "集合に属する上限なら最大元"

Introduction "上限が集合の元であるという条件を加えます。"

/-- 集合に属する上限なら最大元。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.SupIn R B s) (hmem : s ∈ B) : TextII.GreatestIn R B s := by
  Hint "所属と上界性が最大元の定義そのものです。"
  exact ⟨hmem, hs.1⟩

NewTheorem TextII.greatestSup

Conclusion "上限と最大元の違いは所属条件です。"
