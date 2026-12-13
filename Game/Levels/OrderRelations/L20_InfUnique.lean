import Game.Topics.OrderRelations

World "OrderRelations"
Level 20
Title "下限の一意性"

Introduction "下限は下界全体の最大元です。上限の双対を証明します。"

/-- 下限の一意性。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.InfIn R B s) (ht : TextII.InfIn R B t) : s = t := by
  Hint "s は下界なので最大下界 t 以下です。"
  have hst : R s t := ht.2 s hs.1
  Hint "逆方向も下限の最大性を使います。"
  have hts : R t s := hs.2 t ht.1
  Hint "反対称性から等号を得ます。"
  exact hR.2.1 s t hst hts

NewDefinition TextII.Lower TextII.InfIn
NewTheorem TextII.supUnique

Conclusion "上限と下限のどちらも存在すれば一意です。"
