import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 39
Title "合併は族の各元を含む"

Introduction "合併は族の各元を含む。仮定と証明目標を確認しましょう。"

/-- 合併は族の各元を含む。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  Hint "J の任意の元を取ります。"
  intro a ha
  Hint "J を証人として合併への所属を示します。"
  exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩

NewTheorem TextII.chainUnionProper

Conclusion "合併は族の各元を含むを証明できました。"
