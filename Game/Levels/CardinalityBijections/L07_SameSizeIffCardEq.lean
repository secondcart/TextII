import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 7
Title "有限型：濃度と要素数の一致"

Introduction "前回の要素数の一意性と今回の濃度の一致を結び付けます。"

/-- 有限型：濃度と要素数の一致。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β := by
  Hint "同値を二方向に分けます。"
  constructor
  Hint "同じ濃度であると仮定します。"
  intro h
  Hint "全単射 e を取り出します。"
  rcases h with ⟨e⟩
  Hint "全単射による要素数の一致を適用します。"
  exact Fintype.card_congr e
  Hint "要素数の等号を仮定します。"
  intro h
  Hint "前問で証明した定理を適用します。"
  exact TextII.cardEqToSize h

NewTheorem TextII.cardEqToSize

Conclusion "ここで証明した内容を次の問題でも利用します。"
