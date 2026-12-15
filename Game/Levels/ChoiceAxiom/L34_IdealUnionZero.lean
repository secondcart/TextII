import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 34
Title "鎖の合併：0を含む"

Introduction "⋃₀ C は集合として与えられた族 C の合併です。Set.mem_sUnion は合併に属することを、族のある元に属することに帰着します。"

/-- 鎖の合併：0を含む。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hne : C.Nonempty) : (0 : R) ∈ ⋃₀ C := by
  Hint "非空性からイデアル J を一つ取ります。"
  rcases hne with ⟨J, hJ⟩
  Hint "J が0を含むので合併も0を含みます。"
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).1⟩

NewTheorem TextII.zeroProperIdeal Set.mem_sUnion

Conclusion "鎖の合併：0を含むを証明できました。"
