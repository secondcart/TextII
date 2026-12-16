import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 14
Title "三進級数の各項は非負"

Introduction "三進級数の各項は非負。\n\nこの問題の最初の方針：得られた証明を現在の結論に適用する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 三進級数の各項は非負。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  Hint "重みも桁も非負なので、積も非負です。"
  Hint (hidden := true) "入力例：`exact mul_nonneg (TextII.weightNonneg n) (TextII.digitBounds (s n)).1`。変数名は画面に合わせてください。"
  exact mul_nonneg (TextII.weightNonneg n) (TextII.digitBounds (s n)).1

NewDefinition TextII.bitTerm
NewTheorem TextII.digitBounds TextII.weightNonneg

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 重みも桁も非負なので、積も非負です。 Lean：`exact mul_nonneg (TextII.weightNonneg n) (TextII.digitBounds (s n)).1`"
