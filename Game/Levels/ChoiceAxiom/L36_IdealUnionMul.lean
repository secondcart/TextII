import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 36
Title "鎖の合併：環の元による乗法の閉性"

Introduction "鎖の合併：環の元による乗法の閉性。仮定と証明目標を確認しましょう。"

/-- 鎖の合併：環の元による乗法の閉性。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (r a : R) (ha : a ∈ ⋃₀ C) : r * a ∈ ⋃₀ C := by
  Hint "a が属するイデアル J を取ります。"
  Hint (hidden := true) "入力例：`rcases Set.mem_sUnion.mp ha with ⟨J, hJ, haJ⟩`。変数名は画面に合わせてください。"
  rcases Set.mem_sUnion.mp ha with ⟨J, hJ, haJ⟩
  Hint "J の乗法の閉性によって積も合併に属します。"
  Hint (hidden := true) "入力例：`exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.2.1 r a haJ⟩`。変数名は画面に合わせてください。"
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.2.1 r a haJ⟩

NewTheorem TextII.idealUnionAdd

Conclusion "鎖の合併：環の元による乗法の閉性を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 a が属するイデアル J を取ります。 Lean：`rcases Set.mem_sUnion.mp ha with ⟨J, hJ, haJ⟩`\n2. 得られた証明を現在の結論に適用する。 J の乗法の閉性によって積も合併に属します。 Lean：`exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.2.1 r a haJ⟩`"
