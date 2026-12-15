import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 21
Title "部分集合であることと元でないことは両立する"

Introduction "部分集合であることと元でないことは両立する。仮定と目標の意味を一つずつ確かめましょう。"

/-- 部分集合であることと元でないことは両立する。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  Hint "部分集合であることと元でないことを別々に示します。"
  constructor
  Hint "補充演習Aを適用します。"
  exact TextII.boundedRussellSubset E A R hR
  Hint "演習22.1(2)を適用します。"
  exact TextII.boundedRussellNotMem E A R hR

NewTheorem TextII.boundedRussellSubset TextII.boundedRussellNotMem

Conclusion "部分集合であることと元でないことは両立するを証明できました。"
