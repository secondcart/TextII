import Game.Topics.Bijections

World "Bijections"
Level 22
Title "片側逆写像の反例：左の合成"

Introduction "Unit は一元型、Bool は二元型です。oneToTwo は false を返し、twoToOne は () を返します。"

/-- 片側逆写像の反例：左の合成。 -/
Statement : TextII.twoToOne ∘ TextII.oneToTwo = id := by
  Hint "Unit の任意の入力 x に対する等号を証明します。"
  Hint (hidden := true) "入力例：`funext x`。変数名は画面に合わせてください。"
  funext x
  Hint "Unit の唯一の元 () の場合だけを考えます。"
  Hint (hidden := true) "入力例：`cases x`。変数名は画面に合わせてください。"
  cases x
  Hint "両辺の値が () であることは定義から成立します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.oneToTwo TextII.twoToOne
NewTheorem TextII.inverseUnique

Conclusion "左側の合成は恒等写像になります。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 Unit の任意の入力 x に対する等号を証明します。 Lean：`funext x`\n2. 現在のゴールに対応する証明操作を行う。 Unit の唯一の元 () の場合だけを考えます。 Lean：`cases x`\n3. 両辺が定義上等しいことを確認する。 両辺の値が () であることは定義から成立します。 Lean：`rfl`"
