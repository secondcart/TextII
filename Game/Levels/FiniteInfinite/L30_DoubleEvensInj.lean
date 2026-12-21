import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 30
Title "正の偶数への写像は単射"

Introduction "
第29問で二重の部分型から値を取り出しました。出力が等しいとき、自然数の等式から二つの入力が等しいことをどう示せますか。
"

/-- 正の偶数への写像は単射。 -/
Statement : Function.Injective TextII.doubleToEvens := by
  Hint "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "出力の等式から、まず正の自然数としての等式を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hpos := congrArg Subtype.val {hab}`"
  have hpos := congrArg Subtype.val hab
  Hint (strict := true) "さらに値を取り出すと、自然数の何と何が等しくなりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : 2 * {a}.val = 2 * {b}.val := congrArg Subtype.val {hpos}`"
  have heq : 2 * a.val = 2 * b.val := congrArg Subtype.val hpos
  Hint "正の自然数の等号を通常の自然数の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "二倍の等号から元の値の等号が従います。"
  Hint (hidden := true) "入力例　`omega`"
  omega

Conclusion "
### 証明を振り返る
2m = 2n なら m = n です。したがって正の自然数を 2 倍する操作は異なる入力を区別します。
"
