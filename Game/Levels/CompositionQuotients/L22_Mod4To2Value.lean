import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 22
Title "法4から法2への写像"

Introduction "
法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

代表元によらない証明を使って定義した mod4To2 の値を確認します。
"

/-- 法4から法2への写像。 -/
Statement (n : ℤ) : TextII.mod4To2 (TextII.qmod 4 n) = TextII.qmod 2 n := by
  Hint (strict := true) "descend の計算規則から等号が成立します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.mod4To2
NewTheorem TextII.mod4To2Respect

Conclusion "
### 紙の証明
法 4 で n の類を取り、商型上の写像に入れます。定義に従えば返ってくるのは n の法 2 での類です。前問の結果が代表元の選び方によらないことを保証します。
"
