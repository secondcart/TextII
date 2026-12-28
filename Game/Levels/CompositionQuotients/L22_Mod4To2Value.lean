import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 22
Title "法4から法2への写像"

Introduction "
第21問の証明で `TextII.qmod 2` を法 4 の商の上に降ろした写像が `TextII.mod4To2` です。n の類を渡すと、どの類が返りますか。
"

/-- 法4から法2への写像。 -/
Statement (n : ℤ) : TextII.mod4To2 (TextII.qmod 4 n) = TextII.qmod 2 n := by
  Hint "商型の上の写像を、代表元 {n} で計算するとどうなりますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.mod4To2
NewTheorem TextII.mod4To2Respect

Conclusion "
### 紙の証明
法 4 で n の類を取り、商型上の写像に入れます。定義に従えば返ってくるのは n の法 2 での類です。第21問の `TextII.mod4To2Respect` が、代表元を替えても結果が変わらないことを保証します。
"
