import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 44
Title "有限型：濃度の大小と要素数の大小"

Introduction "
第43問で、要素数の大小から単射を作れました。逆に、単射があるのに出発側の元の方が多いということは起こりますか。
"

/-- 有限型：濃度の大小と要素数の大小。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "単射の存在を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "単射を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨f⟩`"
  rcases h with ⟨f⟩
  Hint "第17回で利用した要素数比較の定理を使います。"
  Hint (hidden := true) "入力例　`exact Fintype.card_le_of_injective {f} {f}.injective`"
  exact Fintype.card_le_of_injective f f.injective
  Hint "要素数の大小を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "第43問の `TextII.cardLEToSize` で、要素数の不等式から単射の存在を導きます。"
  Hint (hidden := true) "入力例　`exact TextII.cardLEToSize {h}`"
  exact TextII.cardLEToSize h

NewTheorem TextII.cardLEToSize

Conclusion "
### 証明を振り返る
出力の重複しない写像があれば、入力の個数は出力を置ける場所の個数以下です。逆向きは第43問です。したがって有限型では単射による比較と要素数の比較が一致します。
"
