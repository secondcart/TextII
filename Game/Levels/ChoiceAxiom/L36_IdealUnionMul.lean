import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 36
Title "鎖の合併：環の元による乗法の閉性"

Introduction "
可換環の真のイデアルを、0 を含み、加法と環の元による乗法で閉じ、1 を含まない集合として扱います。二つの元を同じイデアルに入れるところで鎖の条件が効きます。

ここで示すのは `r * a ∈ ⋃₀ C` です。
"

/-- 鎖の合併：環の元による乗法の閉性。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (r a : R) (ha : a ∈ ⋃₀ C) : r * a ∈ ⋃₀ C := by
  Hint (strict := true) "{a} が属するイデアル J を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Set.mem_sUnion.mp {ha} with ⟨J, hJ, haJ⟩`"
  rcases Set.mem_sUnion.mp ha with ⟨J, hJ, haJ⟩
  Hint (strict := true) "{J} の乗法の閉性によって積も合併に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_sUnion.mpr ⟨{J}, {hJ}, ({hP} {J} {hJ}).2.2.1 {r} {a} {haJ}⟩`"
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.2.1 r a haJ⟩

NewTheorem TextII.idealUnionAdd

Conclusion "
### 証明を振り返る
合併の元を含むイデアルを一つ選べば、環の任意の元を掛けた結果も同じイデアルに残ります。この性質には二つのイデアルの比較は不要です。
"
