import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 6
Title "具体例：4は出発点の集合に属さない"

Introduction "具体例：4は出発点の集合に属さない。仮定と目標の意味を一つずつ確かめましょう。"

/-- 具体例：4は出発点の集合に属さない。 -/
Statement : (4 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  Hint "非負であっても元の集合に属する必要があります。"
  Hint (hidden := true) "入力例：`change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)`。変数名は画面に合わせてください。"
  change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)
  Hint "4 ≤ 3 が偽であることを確認します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num


Conclusion "具体例：4は出発点の集合に属さないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 非負であっても元の集合に属する必要があります。 Lean：`change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)`\n2. 具体的な数値を計算する。 4 ≤ 3 が偽であることを確認します。 Lean：`norm_num`"
