import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 28
Title "正の自然数を二倍する"

Introduction "
第27問では有限性がどこで必要でしたか。第4回の正の自然数 `TextII.PosNat` を例に調べます。まず `TextII.doublePos` で 2 倍した値を、通常の自然数として読みましょう。
"

/-- 正の自然数を二倍する。 -/
Statement (n : TextII.PosNat) : (TextII.doublePos n).val = 2 * n.val := by
  Hint "`doublePos` の値の定義を確認します。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.doublePos
NewTheorem TextII.noEquivProper

Conclusion "
### 証明を振り返る
正の自然数を 2 倍しても正です。部分型の値として取り出せば、計算は通常の自然数の 2 倍と一致します。
"
