import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 22
Title "三進級数を先頭と尾部に分解する"

Introduction "三進級数を先頭と尾部に分解する。\n\nこの問題の最初の方針：定義上等しい具体的な式に読み替える。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 三進級数を先頭と尾部に分解する。 -/
Statement (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  Hint "無限和の定義を明示します。"
  Hint (hidden := true) "入力例：`change (∑' n : ℕ, TextII.bitTerm s n) = _`。変数名は画面に合わせてください。"
  change (∑' n : ℕ, TextII.bitTerm s n) = _
  Hint "総和可能な級数を先頭項と残りの無限和に分けます。"
  Hint (hidden := true) "入力例：`rw [Summable.tsum_eq_zero_add (TextII.termSummable s)]`。変数名は画面に合わせてください。"
  rw [Summable.tsum_eq_zero_add (TextII.termSummable s)]
  Hint "残りの無限和に尾部の公式を適用します。"
  Hint (hidden := true) "入力例：`rw [TextII.tailSum s]`。変数名は画面に合わせてください。"
  rw [TextII.tailSum s]
  Hint "第0項の重みを計算します。"
  Hint (hidden := true) "入力例：`simp [TextII.bitTerm, TextII.weight]`。変数名は画面に合わせてください。"
  simp [TextII.bitTerm, TextII.weight]

NewTheorem Summable.tsum_eq_zero_add TextII.tailSum

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 無限和の定義を明示します。 Lean：`change (∑' n : ℕ, TextII.bitTerm s n) = _`\n2. 等式または同値を用いて書き換える。 総和可能な級数を先頭項と残りの無限和に分けます。 Lean：`rw [Summable.tsum_eq_zero_add (TextII.termSummable s)]`\n3. 等式または同値を用いて書き換える。 残りの無限和に尾部の公式を適用します。 Lean：`rw [TextII.tailSum s]`\n4. 指定された規則で式を簡約する。 第0項の重みを計算します。 Lean：`simp [TextII.bitTerm, TextII.weight]`"
