import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 20
Title "添字を一つずらした項"

Introduction "添字を一つずらした項。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 添字を一つずらした項。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  Hint "項・重み・尾部を展開し、べきの後続の公式を使います。"
  simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]
  Hint "積の順番と括弧を整理します。"
  ring

NewTheorem pow_succ

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
