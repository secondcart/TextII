import Game.Topics.OrderRelations

World "OrderRelations"
Level 8
Title "最小元の一意性"

Introduction "最大元の証明の向きを反対にします。"

/-- 最小元の一意性。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) (hn : TextII.LeastIn R B n) : m = n := by
  Hint "最小元 m は集合の元 n 以下です。"
  have hmn : R m n := hm.2 n hn.1
  Hint "最小元 n は m 以下です。"
  have hnm : R n m := hn.2 m hm.1
  Hint "双方向の関係から等号を得ます。"
  exact hR.2.1 m n hmn hnm

NewDefinition TextII.LeastIn
NewTheorem TextII.greatestUnique

Conclusion "最小元も存在すれば一意です。"
