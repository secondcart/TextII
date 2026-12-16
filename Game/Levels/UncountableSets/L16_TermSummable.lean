import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 16
Title "比較判定法で三進級数の収束を示す"

Introduction "比較判定法で三進級数の収束を示す。\n\nこの問題の最初の方針：得られた証明を現在の結論に適用する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 比較判定法で三進級数の収束を示す。 -/
Statement (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  Hint "各項の非負性、重み以下であること、重みの級数の収束を順に渡します。"
  Hint (hidden := true) "入力例：`exact Summable.of_nonneg_of_le (TextII.termNonneg s) (TextII.termLe s) TextII.weightSummable`。変数名は画面に合わせてください。"
  exact Summable.of_nonneg_of_le (TextII.termNonneg s) (TextII.termLe s) TextII.weightSummable

NewTheorem Summable.of_nonneg_of_le TextII.weightSummable TextII.termNonneg TextII.termLe

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 各項の非負性、重み以下であること、重みの級数の収束を順に渡します。 Lean：`exact Summable.of_nonneg_of_le (TextII.termNonneg s) (TextII.termLe s) TextII.weightSummable`"
