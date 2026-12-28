import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 7
Title "有限型：濃度と要素数の一致"

Introduction "
第6問で、要素数の一致から全単射を得ました。逆向きに全単射から要素数の一致を読むには、第17回第18問のどの定理が使えますか。
"

/-- 有限型：濃度と要素数の一致。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "同じ濃度であると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "全単射 e を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint "全単射による要素数の一致を適用します。"
  Hint (hidden := true) "入力例　`exact Fintype.card_congr {e}`"
  exact Fintype.card_congr e
  Hint "要素数の等号を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "第6問の `TextII.cardEqToSize` で、要素数の一致から全単射の存在を導きます。"
  Hint (hidden := true) "入力例　`exact TextII.cardEqToSize {h}`"
  exact TextII.cardEqToSize h

NewTheorem TextII.cardEqToSize

Conclusion "
### 証明を振り返る
全単射 e があれば `Fintype.card_congr e` で要素数が一致します。逆に、要素数が一致すれば第6問で同じ番号の元を対応させられます。有限型では、濃度の一致と要素数の一致は同じ条件です。
"
