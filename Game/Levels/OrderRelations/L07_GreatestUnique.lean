import Game.Topics.OrderRelations

World "OrderRelations"
Level 7
Title "最大元の一意性"

Introduction "最大元は集合に属する必要があります。二つ存在したとして反対称性を使います。"

/-- 最大元の一意性。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) (hn : TextII.GreatestIn R B n) : m = n := by
  Hint "m は集合の元なので最大元 n 以下です。"
  have hmn : R m n := hn.2 m hm.1
  Hint "同様に n は m 以下です。"
  have hnm : R n m := hm.2 n hn.1
  Hint "半順序の反対称性から等号を得ます。"
  exact hR.2.1 m n hmn hnm

NewDefinition TextII.GreatestIn

Conclusion "存在は保証しませんが、存在すれば一意です。"
