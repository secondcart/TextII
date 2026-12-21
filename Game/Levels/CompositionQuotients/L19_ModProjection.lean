import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 19
Title "合同類への商写像"

Introduction "
ここからは整数の合同類で試します。`TextII.Mod d` は法 d の商型、`TextII.qmod d` はその射影です。整数 n の行き先を第11問の構成子で表せますか。
"

/-- 合同類への商写像。 -/
Statement (d n : ℤ) : TextII.qmod d n = Quotient.mk (TextII.modSetoid d) n := by
  Hint "整数 {n} を法 {d} の類にする射影を、商型の構成子で読みましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.Mod TextII.qmod
NewTheorem TextII.descendSurjective

Conclusion "
### 証明を振り返る
法 d の商写像は、整数 n を n が代表する合同類に送ります。同じ類を異なる整数で表せることが、剰余の代表を一つ選ぶ操作との違いです。
"
