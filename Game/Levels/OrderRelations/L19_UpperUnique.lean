import Game.Topics.OrderRelations

World "OrderRelations"
Level 19
Title "上限の一意性"

Introduction "
B のすべての元以上にある元を B の上界といいます。上界自身は B に属さなくても構いません。上界のうち最小のものが上限です。第7問と同じく、二つの候補を両方向に比較しましょう。
"

/-- 上限の一意性。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.SupIn R B s) (ht : TextII.SupIn R B t) : s = t := by
  Hint (strict := true) "{t} も上界なので、最小上界 {s} は {t} 以下です。"
  Hint (hidden := true) (strict := true) "入力例　`have hst : {R} {s} {t} := {hs}.2 {t} {ht}.1`"
  have hst : R s t := hs.2 t ht.1
  Hint (strict := true) "今度は {s} を上界として、{t} が上界の中で最小であることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hts : {R} {t} {s} := {ht}.2 {s} {hs}.1`"
  have hts : R t s := ht.2 s hs.1
  Hint "半順序の反対称性から等号を得ます。"
  Hint (hidden := true) "入力例　`exact {hR}.2.1 {s} {t} {hst} {hts}`"
  exact hR.2.1 s t hst hts

NewDefinition TextII.Upper TextII.SupIn
NewTheorem TextII.noGreatestProper

Conclusion "
### 紙の証明
二つの上限 s,t があるとします。t は上界なので、最小の上界 s は t 以下です。逆も同じ理由で t は s 以下です。反対称性から s = t が従います。
"
