import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 43
Title "有限型：要素数の大小から濃度の大小"

Introduction "
第42問の番号の包含を、番号の付いていない二つの有限型の間で使うにはどうしますか。α の番号付け、番号の包含、β の番号付けの逆という三つの写像を合成します。
"

/-- 有限型：要素数の大小から濃度の大小。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  Hint "右から、元を番号に変える写像、番号の包含、番号を元に戻す写像の順に合成しましょう。"
  Hint (hidden := true) "入力例　`apply TextII.sizeLEOfInj ((Fintype.equivFin {β}).symm ∘ TextII.finInclude {h} ∘ Fintype.equivFin {α})`"
  apply TextII.sizeLEOfInj ((Fintype.equivFin β).symm ∘ TextII.finInclude h ∘ Fintype.equivFin α)
  Hint "二つの出力が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "最初の番号付けの単射性を利用します。"
  Hint (hidden := true) "入力例　`apply (Fintype.equivFin {α}).injective`"
  apply (Fintype.equivFin α).injective
  Hint "番号の包含写像の単射性を利用します。"
  Hint (hidden := true) "入力例　`apply TextII.finIncludeInj {h}`"
  apply TextII.finIncludeInj h
  Hint "最後の逆写像の単射性を利用します。"
  Hint (hidden := true) "入力例　`apply (Fintype.equivFin {β}).symm.injective`"
  apply (Fintype.equivFin β).symm.injective
  Hint "合成写像の出力の等号を使います。"
  Hint (hidden := true) "入力例　`exact {hab}`"
  exact hab

NewTheorem TextII.finIncludeInj

Conclusion "
### 証明を振り返る
α の元から番号へ移り、番号の範囲を広げ、β の元へ戻します。どの段階も単射なので合成は単射です。合成の記号 `∘` は右から順に読みます。二つの番号付けは `Fintype.equivFin` が古典的選択で与えます。
"
