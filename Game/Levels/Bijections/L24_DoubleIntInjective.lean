import Game.Topics.Bijections

World "Bijections"
Level 24
Title "整数の二倍は単射"

Introduction "
出力が重ならない写像でも、終域に届かない元があるかもしれません。反例にはそのような元が一つあれば十分です。

doubleInt は整数から整数への写像 n ↦ 2n です。
"

/-- 整数の二倍は単射。 -/
Statement : Function.Injective TextII.doubleInt := by
  Hint (strict := true) "二つの整数と二倍した値の等号を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "整数上の二倍写像の定義を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * {a} = 2 * {b} at {hab}`"
  change 2 * a = 2 * b at hab
  Hint (strict := true) "整数の線形等式から {a} = {b} を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewDefinition TextII.doubleInt

Conclusion "
### 紙の証明
2a = 2b と仮定します。両辺を 2 で約せば a = b です。異なる二入力が同じ値に写ることはないため、この写像は単射です。
"
