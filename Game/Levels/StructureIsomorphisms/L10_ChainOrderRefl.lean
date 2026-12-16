import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 10
Title "二元の鎖の反射性"

Introduction "
順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

ここで示すのは `TextII.RelRefl TextII.chainOrder` です。
"

/-- 二元の鎖の反射性。 -/
Statement : TextII.RelRefl TextII.chainOrder := by
  Hint (strict := true) "任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "等号の場合を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "反射性です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.chainOrder
NewTheorem TextII.eqOrderPartial

Conclusion "
### 証明を振り返る
二元の鎖では等しい場合も順序に含めています。したがって false も true も自分自身以下です。
"
