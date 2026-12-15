import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 21
Title "尾部の級数の和"

Introduction "尾部の級数の和。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 尾部の級数の和。 -/
Statement (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  Hint "項ごとの一致を無限和の等号に移します。"
  rw [tsum_congr (TextII.termShift s)]
  Hint "尾部の級数も総和可能なので定数を外に出せます。"
  exact Summable.tsum_mul_left (1 / 3 : ℝ) (TextII.termSummable (TextII.tailSeq s))

NewTheorem tsum_congr TextII.termShift

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
