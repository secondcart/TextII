import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 5
Title "具体例：−2は条件を満たさない"

Introduction "具体例：−2は条件を満たさない。仮定と目標の意味を一つずつ確かめましょう。"

/-- 具体例：−2は条件を満たさない。 -/
Statement : (-2 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  Hint "所属しないことを連言の否定として表します。"
  change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)
  Hint "−2 は非負ではないので連言は偽です。"
  norm_num


Conclusion "具体例：−2は条件を満たさないを証明できました。"
