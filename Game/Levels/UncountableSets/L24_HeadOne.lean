import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 24
Title "先頭が1なら値は2/3以上"

Introduction "先頭が1なら値は2/3以上。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 先頭が1なら値は2/3以上。 -/
Statement (s : TextII.BitSeq) (h : s 0 = true) : 2 / 3 ≤ TextII.ternary s := by
  Hint "尾部の値が非負であることを取り出します。"
  have hb := (TextII.ternaryBounds (TextII.tailSeq s)).1
  Hint "先頭と尾部に分解し、先頭を true に書き換えます。"
  rw [TextII.headTail s, h]
  Hint "true の桁は実数1です。"
  change (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s)
  Hint "尾部の下界から線形不等式を示します。"
  linarith


Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
