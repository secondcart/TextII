import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 20
Title "添字を一つずらした項"

Introduction "添字を一つずらした項。\n\nこの問題の最初の方針：指定された規則で式を簡約する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 添字を一つずらした項。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  Hint "項・重み・尾部を展開し、べきの後続の公式を使います。"
  Hint (hidden := true) "入力例：`simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]`。変数名は画面に合わせてください。"
  simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]
  Hint "積の順番と括弧を整理します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewTheorem pow_succ

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 指定された規則で式を簡約する。 項・重み・尾部を展開し、べきの後続の公式を使います。 Lean：`simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]`\n2. 環の演算規則で多項式の等式を確認する。 積の順番と括弧を整理します。 Lean：`ring`"
