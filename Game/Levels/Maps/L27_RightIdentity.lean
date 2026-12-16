import Game.Topics.Maps

World "Maps"
Level 27
Title "恒等写像との合成：右"

Introduction "
`g ∘ f` は f を先に計算します。写像の等号を示すには、入力を一つ固定して出力が等しくなる理由を探します。

定義域の恒等写像を f の前に作用させます。
"

/-- 恒等写像との合成：右。 -/
Statement {α β : Type*} (f : α → β) : f ∘ id = f := by
  Hint (strict := true) "任意の入力で値を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`funext x`"
  funext x
  Hint (strict := true) "id {x} は {x} そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.mapIdComp

Conclusion "
### 証明を振り返る
定義域の恒等写像を先に通しても f に届く入力は同じです。右からの合成でも元の写像が残ります。
"
