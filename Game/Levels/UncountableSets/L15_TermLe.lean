import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 15
Title "三進級数の各項は重み以下"

Introduction "三進級数の各項は重み以下。\n\nこの問題の最初の方針：後で利用する中間結果を証明する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 三進級数の各項は重み以下。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s n ≤ TextII.weight n := by
  Hint (strict := true) "桁が1以下である不等式の両辺に、非負な重みを掛けます。"
  Hint (hidden := true) "入力例：`have h := mul_le_mul_of_nonneg_left (TextII.digitBounds (s n)).2 (TextII.weightNonneg n)`。変数名は画面に合わせてください。"
  have h := mul_le_mul_of_nonneg_left (TextII.digitBounds (s n)).2 (TextII.weightNonneg n)
  Hint "右辺の1との積を整理します。"
  Hint (hidden := true) "入力例：`rw [mul_one] at h`。変数名は画面に合わせてください。"
  rw [mul_one] at h
  Hint "左辺は三進級数の項の定義と一致します。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h

NewTheorem mul_le_mul_of_nonneg_left mul_one

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 桁が1以下である不等式の両辺に、非負な重みを掛けます。 Lean：`have h := mul_le_mul_of_nonneg_left (TextII.digitBounds (s n)).2 (TextII.weightNonneg n)`\n2. 等式または同値を用いて書き換える。 右辺の1との積を整理します。 Lean：`rw [mul_one] at h`\n3. 得られた証明を現在の結論に適用する。 左辺は三進級数の項の定義と一致します。 Lean：`exact h`"
