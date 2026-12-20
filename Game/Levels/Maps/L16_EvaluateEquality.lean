import Game.Doc.Support
import Game.Topics.Maps

World "Maps"
Level 16
Title "写像の等号から値の等号へ"

Introduction "
第10問では各点の等式から写像の等号を示しました。逆に、すでに `h : f = g` があるとき、ある入力 x での等式を取り出すには `congrFun h x` を使います。
"

/-- 写像の等号から値の等号へ。 -/
Statement {α β : Type*} (f g : α → β) (h : f = g) (x : α) : f x = g x := by
  Hint "写像の等式 {h} と入力 {x} を、値の等式を返す補題に渡しましょう。"
  Hint (hidden := true) "入力例　`exact congrFun {h} {x}`"
  exact congrFun h x

NewTheorem congrFun

Conclusion "
### 証明を振り返る
`congrFun h x` は二つの写像が等しいという仮定から、入力 x での値の等式を取り出します。第10問の `funext` で写像の等号を示すときは、すべての入力で値が一致することが必要でした。
"
