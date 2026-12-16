import Game.Doc.Support
import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 14
Title "三進級数の各項は非負"

Introduction "
`bitTerm s n` は、重みと第 n 成分の値の積です。成分を実数に直した値は 0 か 1 です。
"

/-- 三進級数の各項は非負。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  Hint (strict := true) "積の非負性を示すには、重みと桁の値がともに非負なら十分です。"
  Hint (hidden := true) (strict := true) "入力例　`apply mul_nonneg`"
  apply mul_nonneg
  Hint (strict := true) "一つ目の因子は、前問で扱った第 n 桁の重みです。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.weightNonneg {n}`"
  exact TextII.weightNonneg n
  Hint (strict := true) "二つ目の因子には、桁の上下の評価のうち下側を使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`exact (TextII.digitBounds ({s} {n})).1`"
  exact (TextII.digitBounds (s n)).1

NewDefinition TextII.bitTerm
NewTheorem TextII.digitBounds TextII.weightNonneg

Conclusion "
### 紙の証明
重みは非負で、桁の値も 0 または 1 なので非負です。二つの非負の数を掛けた各項は非負です。
"
