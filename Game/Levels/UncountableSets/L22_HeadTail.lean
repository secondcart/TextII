import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 22
Title "三進級数を先頭と尾部に分解する"

Introduction "
先頭の桁だけを取り出し、残りの寄与を尾部の値で表します。次の問題ではこの分解式を使い、先頭の桁を数値から読み取ります。
"

/-- 三進級数を先頭と尾部に分解する。 -/
Statement (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  Hint (strict := true) "三進符号を各項の無限和として書きます。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.ternary`"
  unfold TextII.ternary
  Hint (strict := true) "収束しているので、第 0 項と第 1 項以降の和に分けられます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.firstTerm (TextII.termSummable {s})]`"
  rw [TextII.firstTerm (TextII.termSummable s)]
  Hint (strict := true) "第 1 項以降の和に、前問の尾部の公式を使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.tailSum {s}]`"
  rw [TextII.tailSum s]
  Hint (strict := true) "第 0 項の重みでは公比が 0 乗されるので、係数は 2/3 です。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.bitTerm, TextII.weight, TextII.ternary]`"
  simp [TextII.bitTerm, TextII.weight, TextII.ternary]

NewTheorem TextII.firstTerm TextII.tailSum

Conclusion "
### 紙の証明
収束する級数から先頭だけを取り出します。先頭は 2/3 と最初の桁の値の積です。残りは尾部の値の 1/3 倍だから、この二つを足せばもとの三進符号になります。
"
