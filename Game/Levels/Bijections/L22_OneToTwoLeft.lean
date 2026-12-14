import Game.Topics.Bijections

World "Bijections"
Level 22
Title "片側逆写像の反例：左の合成"

Introduction "Unit は一元型、Bool は二元型です。oneToTwo は false を返し、twoToOne は () を返します。"

/-- 片側逆写像の反例：左の合成。 -/
Statement : TextII.twoToOne ∘ TextII.oneToTwo = id := by
  Hint "Unit の任意の入力 x に対する等号を証明します。"
  funext x
  Hint "Unit の唯一の元 () の場合だけを考えます。"
  cases x
  Hint "両辺の値が () であることは定義から成立します。"
  rfl

NewDefinition TextII.oneToTwo TextII.twoToOne
NewTheorem TextII.inverseUnique

Conclusion "左側の合成は恒等写像になります。"
