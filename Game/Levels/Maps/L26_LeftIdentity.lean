import Game.Topics.Maps

World "Maps"
Level 26
Title "恒等写像との合成：左"

Introduction "
`g ∘ f` は f を先に計算します。写像の等号を示すには、入力を一つ固定して出力が等しくなる理由を探します。

終域の恒等写像を f の後に作用させます。
"

/-- 恒等写像との合成：左。 -/
Statement {α β : Type*} (f : α → β) : id ∘ f = f := by
  Hint (strict := true) "任意の入力で値を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`funext x`"
  funext x
  Hint (strict := true) "id は {f} {x} をそのまま返します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.mapCompAssoc

Conclusion "
### 証明を振り返る
f の出力を恒等写像に渡しても値は変わりません。したがって終域側の恒等写像を左から合成すると f が残ります。
"
