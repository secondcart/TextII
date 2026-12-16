import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 39
Title "合併は族の各元を含む"

Introduction "合併は族の各元を含む。仮定と証明目標を確認しましょう。"

/-- 合併は族の各元を含む。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  Hint "J の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro a ha`。変数名は画面に合わせてください。"
  intro a ha
  Hint "J を証人として合併への所属を示します。"
  Hint (hidden := true) "入力例：`exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩`。変数名は画面に合わせてください。"
  exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩

NewTheorem TextII.chainUnionProper

Conclusion "合併は族の各元を含むを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 J の任意の元を取ります。 Lean：`intro a ha`\n2. 得られた証明を現在の結論に適用する。 J を証人として合併への所属を示します。 Lean：`exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩`"
