import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 28
Title "正の自然数を二倍する"

Introduction "
TextII.PosNat は第4回で導入した正の自然数の型です。doublePos の正値性は n.property と omega で証明されています。
"

/-- 正の自然数を二倍する。 -/
Statement (n : TextII.PosNat) : (TextII.doublePos n).val = 2 * n.val := by
  Hint (strict := true) "doublePos の値の定義を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.doublePos
NewTheorem TextII.noEquivProper

Conclusion "
### 証明を振り返る
正の自然数を 2 倍しても正です。部分型の値として取り出せば、計算は通常の自然数の 2 倍と一致します。
"
