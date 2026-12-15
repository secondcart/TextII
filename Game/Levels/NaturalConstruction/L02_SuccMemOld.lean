import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 2
Title "元の集合の元は後者にも属する"

Introduction "元の集合の元は後者にも属する。仮定と証明目標を確認しましょう。"

/-- 元の集合の元は後者にも属する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  Hint "後者の所属条件に帰着します。"
  apply (hs x y).mpr
  Hint "元の集合に属する場合を選びます。"
  left
  Hint "仮定を利用します。"
  exact hy

NewTheorem TextII.selfMemSucc

Conclusion "元の集合の元は後者にも属するを証明できました。"
