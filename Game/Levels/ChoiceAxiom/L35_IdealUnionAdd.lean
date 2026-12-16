import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 35
Title "鎖の合併：加法の閉性"

Introduction "
加法の閉性を示すには、別々のイデアルに属する二つの元を同じイデアルに入れる必要があります。ここで鎖の仮定が重要です。
"

/-- 鎖の合併：加法の閉性。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (a b : R) (ha : a ∈ ⋃₀ C) (hb : b ∈ ⋃₀ C) : a + b ∈ ⋃₀ C := by
  Hint (strict := true) "{a} を含む族の元 I を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Set.mem_sUnion.mp {ha} with ⟨I, hI, haI⟩`"
  rcases Set.mem_sUnion.mp ha with ⟨I, hI, haI⟩
  Hint (strict := true) "{b} を含む族の元 J を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Set.mem_sUnion.mp {hb} with ⟨J, hJ, hbJ⟩`"
  rcases Set.mem_sUnion.mp hb with ⟨J, hJ, hbJ⟩
  Hint (strict := true) "鎖の比較可能性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hC}.total {hI} {hJ} with hIJ | hJI`"
  rcases hC.total hI hJ with hIJ | hJI
  Hint (strict := true) "{I} が {J} 以下なら {a} と {b} の両方が {J} に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_sUnion.mpr ⟨{J}, {hJ}, ({hP} {J} {hJ}).2.1 {a} {b} ({hIJ} {haI}) {hbJ}⟩`"
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.1 a b (hIJ haI) hbJ⟩
  Hint (strict := true) "{J} が {I} 以下なら両方が {I} に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_sUnion.mpr ⟨{I}, {hI}, ({hP} {I} {hI}).2.1 {a} {b} {haI} ({hJI} {hbJ})⟩`"
  exact Set.mem_sUnion.mpr ⟨I, hI, (hP I hI).2.1 a b haI (hJI hbJ)⟩

NewTheorem TextII.idealUnionZero

Conclusion "
### 証明を振り返る
二元が別々のイデアルに入っていても、鎖なら大きいほうに二元がそろいます。そのイデアルで加法の閉性を使えば、和も合併に入ります。
"
