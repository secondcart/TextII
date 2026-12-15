import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 6
Title "具体例：4は出発点の集合に属さない"

Introduction "具体例：4は出発点の集合に属さない。仮定と目標の意味を一つずつ確かめましょう。"

/-- 具体例：4は出発点の集合に属さない。 -/
Statement : (4 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  Hint "非負であっても元の集合に属する必要があります。"
  change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)
  Hint "4 ≤ 3 が偽であることを確認します。"
  norm_num


Conclusion "具体例：4は出発点の集合に属さないを証明できました。"
