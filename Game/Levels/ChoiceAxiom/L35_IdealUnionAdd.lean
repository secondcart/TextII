import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 35
Title "鎖の合併：加法の閉性"

Introduction "加法の閉性を示すには、別々のイデアルに属する二つの元を同じイデアルに入れる必要があります。ここで鎖の仮定が重要です。"

/-- 鎖の合併：加法の閉性。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (a b : R) (ha : a ∈ ⋃₀ C) (hb : b ∈ ⋃₀ C) : a + b ∈ ⋃₀ C := by
  Hint "a を含む族の元 I を取ります。"
  Hint (hidden := true) "入力例：`rcases Set.mem_sUnion.mp ha with ⟨I, hI, haI⟩`。変数名は画面に合わせてください。"
  rcases Set.mem_sUnion.mp ha with ⟨I, hI, haI⟩
  Hint "b を含む族の元 J を取ります。"
  Hint (hidden := true) "入力例：`rcases Set.mem_sUnion.mp hb with ⟨J, hJ, hbJ⟩`。変数名は画面に合わせてください。"
  rcases Set.mem_sUnion.mp hb with ⟨J, hJ, hbJ⟩
  Hint "鎖の比較可能性を使います。"
  Hint (hidden := true) "入力例：`rcases hC.total hI hJ with hIJ | hJI`。変数名は画面に合わせてください。"
  rcases hC.total hI hJ with hIJ | hJI
  Hint "I が J 以下なら a と b の両方が J に属します。"
  Hint (hidden := true) "入力例：`exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.1 a b (hIJ haI) hbJ⟩`。変数名は画面に合わせてください。"
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.1 a b (hIJ haI) hbJ⟩
  Hint "J が I 以下なら両方が I に属します。"
  Hint (hidden := true) "入力例：`exact Set.mem_sUnion.mpr ⟨I, hI, (hP I hI).2.1 a b haI (hJI hbJ)⟩`。変数名は画面に合わせてください。"
  exact Set.mem_sUnion.mpr ⟨I, hI, (hP I hI).2.1 a b haI (hJI hbJ)⟩

NewTheorem TextII.idealUnionZero

Conclusion "鎖の合併：加法の閉性を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 a を含む族の元 I を取ります。 Lean：`rcases Set.mem_sUnion.mp ha with ⟨I, hI, haI⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 b を含む族の元 J を取ります。 Lean：`rcases Set.mem_sUnion.mp hb with ⟨J, hJ, hbJ⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 鎖の比較可能性を使います。 Lean：`rcases hC.total hI hJ with hIJ | hJI`\n4. 得られた証明を現在の結論に適用する。 I が J 以下なら a と b の両方が J に属します。 Lean：`exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.1 a b (hIJ haI) hbJ⟩`\n5. 得られた証明を現在の結論に適用する。 J が I 以下なら両方が I に属します。 Lean：`exact Set.mem_sUnion.mpr ⟨I, hI, (hP I hI).2.1 a b haI (hJI hbJ)⟩`"
