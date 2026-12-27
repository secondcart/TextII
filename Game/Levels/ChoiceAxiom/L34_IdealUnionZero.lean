import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 34
Title "非空の族の合併に零が入る"

Introduction "
第33問の四つの条件を、イデアルの族 `C` の合併で確かめます。どのイデアルにも 0 が入るのに、なぜ族の非空性が必要なのでしょうか。

`⋃₀ C` は、`C` に属する集合の元をすべて集めた集合です。`Set.mem_sUnion` を使うと、どの集合から来たかを指定できます。
"

/-- 非空の族の合併に零が入る。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hne : C.Nonempty) : (0 : R) ∈ ⋃₀ C := by
  Hint "`{hne}` を分解し、零の所属を確かめられるイデアルを一つ取り出します。"
  Hint (hidden := true) "入力例　`rcases {hne} with ⟨J, hJ⟩`"
  rcases hne with ⟨J, hJ⟩
  Hint "`{hP}` から得た零の所属を、そのイデアルが族に入る証明と組にします。"
  Hint (hidden := true) "入力例　`exact Set.mem_sUnion.mpr ⟨{J}, {hJ}, ({hP} {J} {hJ}).1⟩`"
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).1⟩

NewTheorem Set.mem_sUnion TextII.idealUnionZero
DisabledTheorem TextII.idealUnionZero

Conclusion "
### 証明を振り返る
族が空でなければ、その中のイデアルを一つ取れます。そこに 0 が属すので、合併にも属します。空の族の合併は空集合なので、この条件を満たしません。
"
