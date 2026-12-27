import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 35
Title "鎖の合併が加法で閉じる理由"

Introduction "
`a` と `b` が別々のイデアルから来たとき、二つを足してよいのはどこでしょうか。第24問と同じく、鎖の二元を比較してみましょう。
"

/-- 鎖の合併が加法で閉じる理由。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (a b : R) (ha : a ∈ ⋃₀ C) (hb : b ∈ ⋃₀ C) : a + b ∈ ⋃₀ C := by
  Hint (strict := true) "`Set.mem_sUnion.mp` で、`{a}` がどのイデアルに属していたかを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Set.mem_sUnion.mp {ha} with ⟨I, hI, haI⟩`"
  rcases Set.mem_sUnion.mp ha with ⟨I, hI, haI⟩
  Hint (strict := true) "`{b}` の所属先も取り出しましょう。最初と同じとは限りません。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Set.mem_sUnion.mp {hb} with ⟨J, hJ, hbJ⟩`"
  rcases Set.mem_sUnion.mp hb with ⟨J, hJ, hbJ⟩
  Hint (strict := true) "第24問と同じく `{hC}.total` を使い、包含の向きで場合を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hC}.total {hI} {hJ} with hIJ | hJI`"
  rcases hC.total hI hJ with hIJ | hJI
  Hint "`{I} ⊆ {J}` の枝です。`{a}` の所属を移して `{J}` で加法の閉性を使います。"
  Hint (hidden := true) "入力例　`exact Set.mem_sUnion.mpr ⟨{J}, {hJ}, ({hP} {J} {hJ}).2.1 {a} {b} ({hIJ} {haI}) {hbJ}⟩`"
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.1 a b (hIJ haI) hbJ⟩
  Hint "逆の枝では `{b}` の所属を移し、`{I}` の中で足します。"
  Hint (hidden := true) "入力例　`exact Set.mem_sUnion.mpr ⟨{I}, {hI}, ({hP} {I} {hI}).2.1 {a} {b} {haI} ({hJI} {hbJ})⟩`"
  exact Set.mem_sUnion.mpr ⟨I, hI, (hP I hI).2.1 a b haI (hJI hbJ)⟩

NewTheorem TextII.idealUnionAdd
DisabledTheorem TextII.idealUnionAdd

Conclusion "
### 証明を振り返る
所属先を `I` と `J` とします。`I ⊆ J` なら `J` の中で、`J ⊆ I` なら `I` の中で足せます。第24問と同じく `hC.total` が等しい場合も含めて比較を与えるので、どの場合でも和が合併に入ります。
"
