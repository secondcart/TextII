import Game.Topics.OrderRelations

World "OrderRelations"
Level 2
Title "正の自然数の整除：反射性"

Introduction "
ここでの台集合は第4回で定義した正の自然数 `TextII.PosNat` です。`TextII.dvdOrder a b` は「a が b を割り切る」という関係です。まず、自分自身を割り切れることを確かめましょう。画面の `↑a` は `a.val` を表します。
"

/-- 正の自然数の整除：反射性。 -/
Statement : TextII.RelRefl TextII.dvdOrder := by
  Hint "任意の正の自然数 a を取ります。"
  Hint (hidden := true) "入力例　`intro a`"
  intro a
  Hint "{a} に何を掛ければ、もとの値がそのまま得られますか。"
  Hint (hidden := true) "入力例　`refine ⟨1, ?_⟩`"
  refine ⟨1, ?_⟩
  Hint "選んだ商を掛けた結果がもとの値と一致することを計算しましょう。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewDefinition TextII.dvdOrder
NewTheorem TextII.subsetPartial

Conclusion "
### 証明を振り返る
正の自然数 a はそれ自身の 1 倍です。台集合を正の自然数に制限しても、同じ商 1 が反射性の証人になります。
"
