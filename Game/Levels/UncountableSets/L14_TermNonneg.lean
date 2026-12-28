import Game.Doc.Support
import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 14
Title "三進級数の各項は非負"

Introduction "
第 n 成分が全体の値を減らすことはあるでしょうか。

`TextII.bitTerm s n` は、その位置の重みと `TextII.digit (s n)` の積です。二つの因子の下界を別々に探してください。
"

/-- 三進級数の各項は非負。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  Hint "積の非負性を示すには、重みと桁の値がともに非負なら十分です。"
  Hint (hidden := true) "入力例　`apply mul_nonneg`"
  apply mul_nonneg
  Hint "一つ目の因子は第 {n} 桁の重みです。第13問の `TextII.weightNonneg` を使えます。"
  Hint (hidden := true) "入力例　`exact TextII.weightNonneg {n}`"
  exact TextII.weightNonneg n
  Hint "二つ目の因子には、桁の上下の評価のうち下側を使いましょう。"
  Hint (hidden := true) "入力例　`exact (TextII.digitBounds ({s} {n})).1`"
  exact (TextII.digitBounds (s n)).1

NewDefinition TextII.bitTerm
NewTheorem TextII.digitBounds TextII.weightNonneg

Conclusion "
### 紙の証明
第13問より重みは非負です。第10問より桁を表す実数も非負です。したがって積である第 n 項は非負です。
"
