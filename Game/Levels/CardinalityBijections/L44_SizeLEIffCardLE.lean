import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 44
Title "有限型：濃度の大小と要素数の大小"

Introduction "有限型では濃度の大小は要素数の大小と一致します。"

/-- 有限型：濃度の大小と要素数の大小。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β := by
  Hint "同値を二方向に分けます。"
  constructor
  Hint "単射の存在を仮定します。"
  intro h
  Hint "単射を取り出します。"
  rcases h with ⟨f⟩
  Hint "第17回で利用した要素数比較の定理を使います。"
  exact Fintype.card_le_of_injective f f.injective
  Hint "要素数の大小を仮定します。"
  intro h
  Hint "前問の番号の包含写像を利用した定理を使います。"
  exact TextII.cardLEToSize h

NewTheorem TextII.cardLEToSize

Conclusion "ここで証明した内容を次の問題でも利用します。"
