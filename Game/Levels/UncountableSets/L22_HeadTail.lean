import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 22
Title "三進級数を先頭と尾部に分解する"

Introduction "
先頭の一項を取り出すと、三進級数の値はどんな二つの量に分かれますか。

先頭の寄与は `s 0` だけで決まります。残りの和は第21問の形にそろえてください。
"

/-- 三進級数を先頭と尾部に分解する。 -/
Statement (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  Hint "三進級数を各項の無限和として書きます。"
  Hint (hidden := true) "入力例　`unfold TextII.ternary`"
  unfold TextII.ternary
  Hint "収束しているので、第 0 項と第 1 項以降の和に分けられます。"
  Hint (hidden := true) "入力例　`rw [TextII.firstTerm (TextII.termSummable {s})]`"
  rw [TextII.firstTerm (TextII.termSummable s)]
  Hint "添字 1 以降の和を、第21問の尾部の公式 `TextII.tailSum` で書き換えましょう。"
  Hint (hidden := true) "入力例　`rw [TextII.tailSum {s}]`"
  rw [TextII.tailSum s]
  Hint "第 0 項の重みでは公比が 0 乗されるので、係数は 2/3 です。"
  Hint (hidden := true) "入力例　`simp [TextII.bitTerm, TextII.weight, TextII.ternary]`"
  simp [TextII.bitTerm, TextII.weight, TextII.ternary]

NewTheorem TextII.firstTerm TextII.tailSum tsum_congr

Conclusion "
### 紙の証明
先頭が `false` なら最初の寄与は 0、`true` なら 2/3 です。どちらの場合も残りは尾部の値の 1/3 倍です。この分解式を使って、先頭を実数値から読み取ります。
"
