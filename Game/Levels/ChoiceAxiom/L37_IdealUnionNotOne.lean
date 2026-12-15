import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 37
Title "鎖の合併：1を含まない"

Introduction "鎖の合併：1を含まない。仮定と証明目標を確認しましょう。"

/-- 鎖の合併：1を含まない。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) : (1 : R) ∉ ⋃₀ C := by
  Hint "1 が合併に属すると仮定します。"
  intro h1
  Hint "1 を含むイデアル J が存在します。"
  rcases Set.mem_sUnion.mp h1 with ⟨J, hJ, h1J⟩
  Hint "J が真のイデアルであることに矛盾します。"
  exact (hP J hJ).2.2.2 h1J

NewTheorem TextII.idealUnionMul

Conclusion "鎖の合併：1を含まないを証明できました。"
