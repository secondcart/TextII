import Game.Topics.OrderRelations

World "OrderRelations"
Level 20
Title "下限の一意性"

Introduction "
上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

下限は下界全体の最大元です。上限の双対を証明します。
"

/-- 下限の一意性。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.InfIn R B s) (ht : TextII.InfIn R B t) : s = t := by
  Hint (strict := true) "{s} は下界なので最大下界 {t} 以下です。"
  Hint (hidden := true) (strict := true) "入力例　`have hst : {R} {s} {t} := {ht}.2 {s} {hs}.1`"
  have hst : R s t := ht.2 s hs.1
  Hint (strict := true) "逆方向も下限の最大性を使います。途中で使う `{R} {t} {s}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hts : {R} {t} {s} := {hs}.2 {t} {ht}.1`"
  have hts : R t s := hs.2 t ht.1
  Hint (strict := true) "目標は `{s} = {t}` です。反対称性から等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hR}.2.1 {s} {t} {hst} {hts}`"
  exact hR.2.1 s t hst hts

NewDefinition TextII.Lower TextII.InfIn
NewTheorem TextII.supUnique

Conclusion "
### 紙の証明
s,t はともに下界です。s が最大の下界であることから t ≤ s、t が最大の下界であることから s ≤ t を得ます。反対称性によって二つは一致します。
"
