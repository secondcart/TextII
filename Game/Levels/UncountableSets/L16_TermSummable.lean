import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 16
Title "比較判定法で三進級数の収束を示す"

Introduction "比較判定法で三進級数の収束を示す。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 比較判定法で三進級数の収束を示す。 -/
Statement (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  Hint "各項の非負性、重み以下であること、重みの級数の収束を順に渡します。"
  exact Summable.of_nonneg_of_le (TextII.termNonneg s) (TextII.termLe s) TextII.weightSummable

NewTheorem Summable.of_nonneg_of_le TextII.weightSummable TextII.termNonneg TextII.termLe

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
