import Game.Topics.OrderRelations

World "OrderRelations"
Level 19
Title "上限の一意性"

Introduction "
上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

上界は B の元である必要がありません。上限は上界全体の最小元です。
"

/-- 上限の一意性。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.SupIn R B s) (ht : TextII.SupIn R B t) : s = t := by
  Hint (strict := true) "{t} も上界なので、最小上界 {s} は {t} 以下です。"
  Hint (hidden := true) (strict := true) "入力例　`have hst : {R} {s} {t} := {hs}.2 {t} {ht}.1`"
  have hst : R s t := hs.2 t ht.1
  Hint (strict := true) "逆向きにも上限の最小性を使います。途中で使う `{R} {t} {s}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hts : {R} {t} {s} := {ht}.2 {s} {hs}.1`"
  have hts : R t s := ht.2 s hs.1
  Hint (strict := true) "半順序の反対称性から等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hR}.2.1 {s} {t} {hst} {hts}`"
  exact hR.2.1 s t hst hts

NewDefinition TextII.Upper TextII.SupIn
NewTheorem TextII.noGreatestProper

Conclusion "
### 紙の証明
二つの上限 s,t があるとします。t は上界なので、最小の上界 s は t 以下です。逆も同じ理由で t は s 以下です。反対称性から s = t が従います。
"
