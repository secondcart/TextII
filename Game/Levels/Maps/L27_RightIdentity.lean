import Game.Topics.Maps

World "Maps"
Level 27
Title "恒等写像との合成：右"

Introduction "
今度は `id` を f の右に置きます。第26問とは恒等写像が作用する場所が違います。最初の入力が f に届くまでを追ってみましょう。
"

/-- 恒等写像との合成：右。 -/
Statement {α β : Type*} (f : α → β) : f ∘ id = f := by
  Hint "第26問と同じく、合成と元の写像を一つの入力で比べましょう。"
  Hint (hidden := true) "入力例　`funext x`"
  funext x
  Hint "`id {x}` は {x} そのものです。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.mapIdComp

Conclusion "
### 証明を振り返る
定義域の恒等写像を先に通しても f に届く入力は同じです。右からの合成でも元の写像が残ります。
"
