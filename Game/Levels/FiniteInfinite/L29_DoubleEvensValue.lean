import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 29
Title "終域を正の偶数全体に変更する"

Introduction "
positiveEvens は正の自然数の部分集合です。doubleToEvens n の値は二重の部分型になっています。
"

/-- 終域を正の偶数全体に変更する。 -/
Statement (n : TextII.PosNat) : (TextII.doubleToEvens n).val.val = 2 * n.val := by
  Hint (strict := true) "二重の部分型の値を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.positiveEvens TextII.doubleToEvens

Conclusion "
### 証明を振り返る
2n は正で、しかも n の 2 倍なので偶数です。この二条件がそろえば、初めから正の偶数を終域に選べます。
"
