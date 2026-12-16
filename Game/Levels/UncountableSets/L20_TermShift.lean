import Game.Doc.Support
import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 20
Title "添字を一つずらした項"

Introduction "
先頭を除いた列の第 n 成分は、もとの第 n+1 成分です。成分の値は同じでも、位置に応じて重みが変わります。
"

/-- 添字を一つずらした項。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  Hint (strict := true) "桁・重み・尾部の定義を開き、指数 n+1 のべきを n 乗ともう一因子に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]`"
  simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]
  Hint (strict := true) "同じ桁に掛かる因子が左右にそろいました。積の順序と括弧を整理します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTheorem pow_succ congrFun

Conclusion "
### 紙の証明
尾部の第 n 桁の重みは (2/3)(1/3)ⁿ です。元の列では同じ桁が一つ右にあり、重みはその 1/3 倍です。よって元の第 n+1 項は尾部の第 n 項の 1/3 倍です。
"
