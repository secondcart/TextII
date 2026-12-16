import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 21
Title "尾部の級数の和"

Introduction "尾部の級数の和。\n\nこの問題の最初の方針：等式または同値を用いて書き換える。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 尾部の級数の和。 -/
Statement (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  Hint "項ごとの一致を無限和の等号に移します。"
  Hint (hidden := true) "入力例：`rw [tsum_congr (TextII.termShift s)]`。変数名は画面に合わせてください。"
  rw [tsum_congr (TextII.termShift s)]
  Hint "尾部の級数も総和可能なので定数を外に出せます。"
  Hint (hidden := true) "入力例：`exact Summable.tsum_mul_left (1 / 3 : ℝ) (TextII.termSummable (TextII.tailSeq s))`。変数名は画面に合わせてください。"
  exact Summable.tsum_mul_left (1 / 3 : ℝ) (TextII.termSummable (TextII.tailSeq s))

NewTheorem tsum_congr TextII.termShift

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 等式または同値を用いて書き換える。 項ごとの一致を無限和の等号に移します。 Lean：`rw [tsum_congr (TextII.termShift s)]`\n2. 得られた証明を現在の結論に適用する。 尾部の級数も総和可能なので定数を外に出せます。 Lean：`exact Summable.tsum_mul_left (1 / 3 : ℝ) (TextII.termSummable (TextII.tailSeq s))`"
