import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 5
Title "具体例：−2は条件を満たさない"

Introduction "具体例：−2は条件を満たさない。仮定と目標の意味を一つずつ確かめましょう。"

/-- 具体例：−2は条件を満たさない。 -/
Statement : (-2 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  Hint "所属しないことを連言の否定として表します。"
  Hint (hidden := true) "入力例：`change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)`。変数名は画面に合わせてください。"
  change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)
  Hint "−2 は非負ではないので連言は偽です。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num


Conclusion "具体例：−2は条件を満たさないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 所属しないことを連言の否定として表します。 Lean：`change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)`\n2. 具体的な数値を計算する。 −2 は非負ではないので連言は偽です。 Lean：`norm_num`"
