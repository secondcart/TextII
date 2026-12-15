import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 19
Title "ω は任意の帰納的集合の部分集合"

Introduction "K は I の部分集合とは限りません。I と K の共通部分を候補として用いることが核心です。"

/-- ω は任意の帰納的集合の部分集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I ⊆ K := by
  Hint "ω の任意の元を取ります。"
  intro x hx
  Hint "I と K の共通部分は I の部分集合です。"
  have hSub : I ∩ K ⊆ I := TextII.natInterSubset I K
  Hint "共通部分も帰納的です。"
  have hInd : TextII.IsInductiveSet z s (I ∩ K) := TextII.interInductive z s I K hI hK
  Hint "共通部分は ω を定める候補の一つです。"
  have h : x ∈ I ∩ K := (TextII.memOmega z s I x).mp hx (I ∩ K) hSub hInd
  Hint "したがって x は K に属します。"
  exact h.2

NewTheorem TextII.natInterSubset

Conclusion "ω は任意の帰納的集合の部分集合を証明できました。"
