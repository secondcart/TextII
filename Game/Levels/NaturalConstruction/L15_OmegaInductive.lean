import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 15
Title "ω 自身は帰納的集合"

Introduction "ω 自身は帰納的集合。仮定と証明目標を確認しましょう。"

/-- ω 自身は帰納的集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) : TextII.IsInductiveSet z s (TextII.omegaOf z s I) := by
  Hint "0の所属と後者への閉性を示します。"
  constructor
  Hint "0の所属は証明済みです。"
  exact TextII.omegaZero z s I
  Hint "任意の ω の元を取ります。"
  intro x hx
  Hint "後者についての閉性を適用します。"
  exact TextII.omegaSucc z s I x hx

NewTheorem TextII.omegaSucc

Conclusion "ω 自身は帰納的集合を証明できました。"
