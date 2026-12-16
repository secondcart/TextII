import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 21
Title "尾部の級数の和"

Introduction "
前問で得た各項の関係を和に移します。比較する相手は、先頭を取り除いた新しい列の三進級数です。
"

/-- 尾部の級数の和。 -/
Statement (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  Hint (strict := true) "尾部の級数が収束するので、和の等号を定数倍した各項の等号に帰着できます。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.scaleTotal (TextII.termSummable (TextII.tailSeq {s}))`"
  apply TextII.scaleTotal (TextII.termSummable (TextII.tailSeq s))
  Hint (strict := true) "添字をずらしたとき、同じ桁の寄与がちょうど 1/3 倍になることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.termShift {s}`"
  exact TextII.termShift s

NewTheorem TextII.scaleTotal TextII.termShift

Conclusion "
### 紙の証明
尾部の三進級数は収束します。もとの第 n+1 項は尾部の第 n 項の 1/3 倍です。すべての項を足して係数を外に出すと、求める和は尾部の値の 1/3 倍になります。
"
