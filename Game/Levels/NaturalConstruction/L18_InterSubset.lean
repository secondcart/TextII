import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 18
Title "共通部分は左側の集合の部分集合"

Introduction "共通部分は左側の集合の部分集合。仮定と証明目標を確認しましょう。"

/-- 共通部分は左側の集合の部分集合。 -/
Statement {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  Hint "共通部分の元を取ります。"
  intro x hx
  Hint "共通部分の所属条件の第一成分を使います。"
  exact hx.1

NewTheorem TextII.interInductive

Conclusion "共通部分は左側の集合の部分集合を証明できました。"
