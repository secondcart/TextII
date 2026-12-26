import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 25
Title "異なる先頭なら三進級数の値も異なる"

Introduction "
二進小数では、最初の桁の違いを残りの桁で埋められる場合があります。桁を 0 と 2 に限った三進展開でも同じことが起きますか。

第23・24問で得た二つの区間の端を比べてみましょう。
"

/-- 異なる先頭なら三進級数の値も異なる。 -/
Statement (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  Hint "二つの級数の値が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "{a} の先頭は `false` です。第23問で得た上界を使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h₁ := TextII.headZeroUpper {a} {ha}`"
  have h₁ := TextII.headZeroUpper a ha
  Hint (strict := true) "{b} の先頭は `true` です。第24問で得た下界を使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h₂ := TextII.headOneLower {b} {hb}`"
  have h₂ := TextII.headOneLower b hb
  Hint "二つの範囲は交わらないので矛盾します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.headZeroUpper TextII.headOneLower

Conclusion "
### 証明を振り返る
一方が高々 1/3、他方が少なくとも 2/3 です。間には幅 1/3 の隔たりがあり、端点でも重なりません。したがって二列の値は異なります。
"
