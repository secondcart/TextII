import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 43
Title "有限型：要素数の大小から濃度の大小"

Introduction "
濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

α の番号付け、番号の包含写像、β の番号付けの逆を合成します。
"

/-- 有限型：要素数の大小から濃度の大小。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  Hint (strict := true) "三つの写像を合成した写像を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.sizeLEOfInj (fun a : {α} => (Fintype.equivFin {β}).symm (TextII.finInclude {h} (Fintype.equivFin {α} a)))`"
  apply TextII.sizeLEOfInj (fun a : α => (Fintype.equivFin β).symm (TextII.finInclude h (Fintype.equivFin α a)))
  Hint (strict := true) "二つの出力が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "最初の番号付けの単射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (Fintype.equivFin {α}).injective`"
  apply (Fintype.equivFin α).injective
  Hint (strict := true) "番号の包含写像の単射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.finIncludeInj {h}`"
  apply TextII.finIncludeInj h
  Hint (strict := true) "最後の逆写像の単射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (Fintype.equivFin {β}).symm.injective`"
  apply (Fintype.equivFin β).symm.injective
  Hint (strict := true) "合成写像の出力の等号を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hab}`"
  exact hab

NewTheorem TextII.finIncludeInj

Conclusion "
### 証明を振り返る
二つの有限型に番号を振り、小さいほうの番号を大きいほうの番号として読み直します。対応する元に戻すと目的の単射になります。
"
