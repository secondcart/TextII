import Game.Doc.Support
import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 20
Title "添字を一つずらした項"

Introduction "
元の列と尾部で、同じ成分の重みを比べるとどちらが大きいでしょうか。

第19問で対応させた二つの位置では、重みのべきの指数が一つ違います。
"

/-- 添字を一つずらした項。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  Hint "桁・重み・尾部の定義を開き、指数 n+1 のべきを n 乗ともう一因子に分けます。"
  Hint (hidden := true) "入力例　`simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]`"
  simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]
  Hint "同じ桁に掛かる因子が左右にそろいました。積の順序と括弧を整理します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem pow_succ

Conclusion "
### 紙の証明
元の列では尾部よりも右に一桁あるため、元の項は尾部の対応する項の 1/3 倍です。`pow_succ` が、この一桁分を積の形で取り出します。
"
