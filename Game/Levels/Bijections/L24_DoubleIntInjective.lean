import Game.Topics.Bijections

World "Bijections"
Level 24
Title "整数の二倍は単射"

Introduction "
実数で調べた一次写像を思い出し、整数を 2 倍する `TextII.doubleInt` を考えます。二つの整数を 2 倍して等しくなったら、元の整数も等しいでしょうか。
"

/-- 整数の二倍は単射。 -/
Statement : Function.Injective TextII.doubleInt := by
  Hint "二つの整数と二倍した値の等号を導入します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "仮定 {hab} を、二つの整数をそれぞれ 2 倍した等式に直しましょう。"
  Hint (hidden := true) "入力例　`change 2 * {a} = 2 * {b} at {hab}`"
  change 2 * a = 2 * b at hab
  Hint "整数の線形等式から {a} = {b} を導きます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewDefinition TextII.doubleInt

Conclusion "
### 紙の証明
2a = 2b と仮定します。両辺を 2 で約せば a = b です。異なる二入力が同じ値に写ることはないため、この写像は単射です。
"
