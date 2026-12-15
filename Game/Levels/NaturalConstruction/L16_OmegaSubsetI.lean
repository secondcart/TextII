import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 16
Title "ω は出発点 I の部分集合"

Introduction "ω は出発点 I の部分集合。仮定と証明目標を確認しましょう。"

/-- ω は出発点 I の部分集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  Hint "ω の任意の元を取ります。"
  intro x hx
  Hint "I 自身が候補に含まれることを使います。"
  exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)

NewTheorem TextII.omegaInductive

Conclusion "ω は出発点 I の部分集合を証明できました。"
