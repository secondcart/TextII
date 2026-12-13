import Game.Topics.OrderRelations

World "OrderRelations"
Level 19
Title "上限の一意性"

Introduction "上界は B の元である必要がありません。上限は上界全体の最小元です。"

/-- 上限の一意性。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.SupIn R B s) (ht : TextII.SupIn R B t) : s = t := by
  Hint "t も上界なので、最小上界 s は t 以下です。"
  have hst : R s t := hs.2 t ht.1
  Hint "逆向きにも上限の最小性を使います。"
  have hts : R t s := ht.2 s hs.1
  Hint "半順序の反対称性から等号を得ます。"
  exact hR.2.1 s t hst hts

NewDefinition TextII.Upper TextII.SupIn
NewTheorem TextII.noGreatestProper

Conclusion "最大元の一意性の証明と比較しましょう。"
