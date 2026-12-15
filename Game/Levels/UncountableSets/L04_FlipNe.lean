import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 4
Title "反転した値は元と異なる"

Introduction "反転した値は元と異なる。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 反転した値は元と異なる。 -/
Statement (b : Bool) : (!b) ≠ b := by
  Hint "Bool の二つの場合を調べます。`<;>` は生じたすべてのゴールに decide を実行します。"
  cases b <;> decide


Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
