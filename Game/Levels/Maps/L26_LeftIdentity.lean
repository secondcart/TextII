import Game.Topics.Maps

World "Maps"
Level 26
Title "恒等写像との合成：左"

Introduction "
第17問の恒等写像を f の左に置きます。`f : α → β` のとき、ここで使う `id` はどの型の元を受け取るでしょうか。
"

/-- 恒等写像との合成：左。 -/
Statement {α β : Type*} (f : α → β) : id ∘ f = f := by
  Hint "等しいことを示したいのは写像です。任意の入力での値の比較に直せますか。"
  Hint (hidden := true) "入力例　`funext x`"
  funext x
  Hint "出力 `{f} {x}` をそのまま返す写像が左にあります。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.mapCompAssoc

Conclusion "
### 証明を振り返る
f の出力を恒等写像に渡しても値は変わりません。したがって終域側の恒等写像を左から合成すると f が残ります。
"
