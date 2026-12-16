import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 4
Title "反転した値は元と異なる"

Introduction "反転した値は元と異なる。\n\nこの問題の最初の方針：ゴールの形を確認する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 反転した値は元と異なる。 -/
Statement (b : Bool) : (!b) ≠ b := by
  Hint "Bool の二つの場合を調べます。 は生じたすべてのゴールに decide を実行します。"
  Hint (hidden := true) "Bool の二つの場合を調べます。`<;>` は生じたすべてのゴールに decide を実行します。"
  cases b <;> decide


Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 Lean：`cases b <;> decide`"
