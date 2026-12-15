import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 30
Title "演習25.1(5)：1から始まる数学的帰納法"

Introduction "A に0を加えた集合が ω であることを示し、0を除いて A と正の部分の一致を証明します。"

/-- 演習25.1(5)：1から始まる数学的帰納法。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : A = TextII.positivePart z s I := by
  Hint "0を加えた集合に0からの帰納法を適用します。"
  have heq : TextII.adjoinZero z A = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.adjoinZero z A) hI (TextII.adjoinZeroSubset z s I A hSub) (TextII.adjoinZeroInductive z s A h1 hStep)
  Hint "相互包含を示します。"
  apply Set.Subset.antisymm
  Hint "順方向は仮定です。"
  exact hSub
  Hint "正の部分の任意の元を取ります。"
  intro x hx
  Hint "正の部分は ω に含まれます。"
  have hxO : x ∈ TextII.omegaOf z s I := hx.1
  Hint "0を加えた集合への所属に変換します。"
  rw [← heq] at hxO
  Hint "A の元である場合と0の場合に分けます。"
  rcases hxO with ha | hz
  Hint "A の元なら結論そのものです。"
  exact ha
  Hint "正の部分には0が含まれないため矛盾します。"
  exact False.elim (hx.2 hz)

NewTheorem TextII.adjoinZeroInductive

Conclusion "演習25.1(5)：1から始まる数学的帰納法を証明できました。"
