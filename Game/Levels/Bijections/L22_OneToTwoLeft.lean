import Game.Topics.Bijections

World "Bijections"
Level 22
Title "片側逆写像の反例：左の合成"

Introduction "
Unit は一元型、Bool は二元型です。oneToTwo は false を返し、twoToOne は () を返します。
"

/-- 片側逆写像の反例：左の合成。 -/
Statement : TextII.twoToOne ∘ TextII.oneToTwo = id := by
  Hint (strict := true) "Unit の任意の入力 x に対する等号を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`funext x`"
  funext x
  Hint (strict := true) "Unit の唯一の元 () の場合だけを考えます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {x}`"
  cases x
  Hint (strict := true) "両辺の値が () であることは定義から成立します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.oneToTwo TextII.twoToOne
NewTheorem TextII.inverseUnique

Conclusion "
### 証明を振り返る
一元の型から出発して戻ると、戻り先の候補は一つしかありません。この向きの合成は必ず恒等写像です。
"
