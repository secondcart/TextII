import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 19
Title "合同類への商写像"

Introduction "
法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

第11回の modSetoid を再利用して、法 d の商型 Mod d を定義します。
"

/-- 合同類への商写像。 -/
Statement (d n : ℤ) : TextII.qmod d n = Quotient.mk (TextII.modSetoid d) n := by
  Hint (strict := true) "商写像の定義から従います。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.Mod TextII.qmod
NewTheorem TextII.descendSurjective

Conclusion "
### 証明を振り返る
法 d の商写像は、整数 n を n が代表する合同類に送ります。同じ類を異なる整数で表せることが、剰余の代表を一つ選ぶ操作との違いです。
"
