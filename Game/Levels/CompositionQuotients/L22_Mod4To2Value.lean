import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 22
Title "例16.5：法4から法2への写像"

Introduction "代表元によらない証明を使って定義した mod4To2 の値を確認します。"

/-- 例16.5：法4から法2への写像。 -/
Statement (n : ℤ) : TextII.mod4To2 (TextII.qmod 4 n) = TextII.qmod 2 n := by
  Hint "descend の計算規則から等号が成立します。"
  rfl

NewDefinition TextII.mod4To2
NewTheorem TextII.mod4To2Respect

Conclusion "指定された対応が正しい写像として定義できました。"
