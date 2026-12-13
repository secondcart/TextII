import Game.Topics.OrderRelations

World "OrderRelations"
Level 24
Title "集合に属する下限なら最小元"

Introduction "下限が集合に属するとき最小元です。"

/-- 集合に属する下限なら最小元。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.InfIn R B s) (hmem : s ∈ B) : TextII.LeastIn R B s := by
  Hint "所属と下界性が最小元の定義です。"
  exact ⟨hmem, hs.1⟩

NewTheorem TextII.leastInf

Conclusion "下限の存在だけからは最小元の存在は言えません。"
