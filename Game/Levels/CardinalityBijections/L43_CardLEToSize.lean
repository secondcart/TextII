import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 43
Title "有限型：要素数の大小から濃度の大小"

Introduction "α の番号付け、番号の包含写像、β の番号付けの逆を合成します。"

/-- 有限型：要素数の大小から濃度の大小。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  Hint "三つの写像を合成した写像を選びます。"
  apply TextII.sizeLEOfInj (fun a : α => (Fintype.equivFin β).symm (TextII.finInclude h (Fintype.equivFin α a)))
  Hint "二つの出力が等しいと仮定します。"
  intro a b hab
  Hint "最初の番号付けの単射性を利用します。"
  apply (Fintype.equivFin α).injective
  Hint "番号の包含写像の単射性を利用します。"
  apply TextII.finIncludeInj h
  Hint "最後の逆写像の単射性を利用します。"
  apply (Fintype.equivFin β).symm.injective
  Hint "合成写像の出力の等号を使います。"
  exact hab

NewTheorem TextII.finIncludeInj

Conclusion "ここで証明した内容を次の問題でも利用します。"
