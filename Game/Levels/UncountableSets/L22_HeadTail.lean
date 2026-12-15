import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 22
Title "三進級数を先頭と尾部に分解する"

Introduction "三進級数を先頭と尾部に分解する。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 三進級数を先頭と尾部に分解する。 -/
Statement (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  Hint "無限和の定義を明示します。"
  change (∑' n : ℕ, TextII.bitTerm s n) = _
  Hint "総和可能な級数を先頭項と残りの無限和に分けます。"
  rw [Summable.tsum_eq_zero_add (TextII.termSummable s)]
  Hint "残りの無限和に尾部の公式を適用します。"
  rw [TextII.tailSum s]
  Hint "第0項の重みを計算します。"
  simp [TextII.bitTerm, TextII.weight]

NewTheorem Summable.tsum_eq_zero_add TextII.tailSum

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
