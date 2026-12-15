import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 7
Title "型で限定された内包的記法"

Introduction "Set ℤ と書いた時点で、対象は整数に限られます。すべての集合に対する無制限な内包ではありません。"

/-- 型で限定された内包的記法。 -/
Statement (x : ℤ) : x ∈ TextII.allNonnegativeInts ↔ 0 ≤ x := by
  Hint "型が整数に固定されているため、所属条件は非負性そのものです。"
  rfl

NewDefinition TextII.allNonnegativeInts

Conclusion "型で限定された内包的記法を証明できました。"
