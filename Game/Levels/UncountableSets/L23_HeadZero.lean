import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 23
Title "先頭が0なら値は1/3以下"

Introduction "先頭が0なら値は1/3以下。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 先頭が0なら値は1/3以下。 -/
Statement (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  Hint "尾部の値が1以下であることを取り出します。"
  have hb := (TextII.ternaryBounds (TextII.tailSeq s)).2
  Hint "先頭と尾部に分解し、先頭を false に書き換えます。"
  rw [TextII.headTail s, h]
  Hint "false の桁は実数0です。"
  change (2 / 3 : ℝ) * 0 + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) ≤ 1 / 3
  Hint "尾部の上界から線形不等式を示します。"
  linarith

NewTheorem TextII.ternaryBounds TextII.headTail

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
