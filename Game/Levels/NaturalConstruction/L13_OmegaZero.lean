import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 13
Title "ω は0を含む"

Introduction "ω は0を含む。仮定と証明目標を確認しましょう。"

/-- ω は0を含む。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  Hint "全候補への所属を示します。"
  apply (TextII.memOmega z s I z).mpr
  Hint "任意の帰納的部分集合を取ります。"
  intro J hJI hJ
  Hint "すべての帰納的集合は0を含みます。"
  exact hJ.1

NewTheorem TextII.memOmega

Conclusion "ω は0を含むを証明できました。"
