import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 30
Title "正の偶数への写像は単射"

Introduction "
正の自然数を 2 倍すると正の偶数が並びます。どの集合を終域に取るとこの対応が全単射になるでしょうか。

二重の部分型の値を取り出し、自然数の二倍の等号から入力の等号を示します。
"

/-- 正の偶数への写像は単射。 -/
Statement : Function.Injective TextII.doubleToEvens := by
  Hint (strict := true) "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "等号の両辺から元の自然数を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : 2 * {a}.val = 2 * {b}.val := congrArg (fun y : TextII.positiveEvens => y.val.val) {hab}`"
  have heq : 2 * a.val = 2 * b.val := congrArg (fun y : TextII.positiveEvens => y.val.val) hab
  Hint (strict := true) "正の自然数の等号を通常の自然数の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "二倍の等号から元の値の等号が従います。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

Conclusion "
### 証明を振り返る
2m = 2n なら m = n です。したがって正の自然数を 2 倍する操作は異なる入力を区別します。
"
