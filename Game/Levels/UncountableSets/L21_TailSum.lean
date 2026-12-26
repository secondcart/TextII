import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 21
Title "尾部の級数の和"

Introduction "
第20問で現れた係数を、無限和の外に出してよいでしょうか。

第 1 項以降を足す和と、尾部を第 0 項から足す和を比べます。どの列の収束が使えますか。
"

/-- 尾部の級数の和。 -/
Statement (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  Hint "尾部の級数が収束するので、和の等号を定数倍した各項の等号に帰着できます。"
  Hint (hidden := true) "入力例　`apply TextII.scaleTotal (TextII.termSummable (TextII.tailSeq {s}))`"
  apply TextII.scaleTotal (TextII.termSummable (TextII.tailSeq s))
  Hint "添字をずらしたとき、同じ桁の寄与がちょうど 1/3 倍になることを使います。"
  Hint (hidden := true) "入力例　`exact TextII.termShift {s}`"
  exact TextII.termShift s

NewTheorem TextII.scaleTotal TextII.termShift

Conclusion "
### 紙の証明
第16問の収束は尾部にも使えます。各項が同じ比で対応するので、元の第 1 項以降の和は尾部の三進級数の値の 1/3 倍です。
"
