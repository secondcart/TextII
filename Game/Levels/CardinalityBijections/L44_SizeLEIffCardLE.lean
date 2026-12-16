import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 44
Title "有限型：濃度の大小と要素数の大小"

Introduction "
濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

有限型では濃度の大小は要素数の大小と一致します。
"

/-- 有限型：濃度の大小と要素数の大小。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β := by
  Hint (strict := true) "同値を二方向に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "単射の存在を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨f⟩`"
  rcases h with ⟨f⟩
  Hint (strict := true) "第17回で利用した要素数比較の定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact Fintype.card_le_of_injective {f} {f}.injective`"
  exact Fintype.card_le_of_injective f f.injective
  Hint (strict := true) "要素数の大小を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "前問の番号の包含写像を利用した定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cardLEToSize {h}`"
  exact TextII.cardLEToSize h

NewTheorem TextII.cardLEToSize

Conclusion "
### 証明を振り返る
有限型の間の単射があれば、元を重複なく置く場所が足りていることになります。逆に要素数が足りれば、番号を利用して単射を作れます。
"
