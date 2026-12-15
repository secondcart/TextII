import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 4
Title "具体例：2は限定した集合に属する"

Introduction "−3 以上 3 以下の整数から非負の元だけを取り出します。2 は元の集合に属し、さらに非負です。"

/-- 具体例：2は限定した集合に属する。 -/
Statement : (2 : ℤ) ∈ TextII.nonnegativeSmallInts := by
  Hint "三つの不等式に展開します。"
  change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2
  Hint "具体的な数の大小関係を計算します。"
  norm_num

NewDefinition TextII.smallInts TextII.nonnegativeSmallInts

Conclusion "具体例：2は限定した集合に属するを証明できました。"
