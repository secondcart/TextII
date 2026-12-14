import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 19
Title "合同類への商写像"

Introduction "第11回の modSetoid を再利用して、法 d の商型 Mod d を定義します。"

/-- 合同類への商写像。 -/
Statement (d n : ℤ) : TextII.qmod d n = Quotient.mk (TextII.modSetoid d) n := by
  Hint "商写像の定義から従います。"
  rfl

NewDefinition TextII.Mod TextII.qmod
NewTheorem TextII.descendSurjective

Conclusion "法を変えて同じ構成を使えます。"
