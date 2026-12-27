import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 30
Title "1 から始まる数学的帰納法"

Introduction "
第28・29問を合わせると、`A` に 0 を補った集合は ω の帰納的部分集合です。そこから 0 を除くと何が残りますか。
"

/-- 1 から始まる数学的帰納法。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : A = TextII.positivePart z s I := by
  Hint (strict := true) "第28問で、0 を補った集合が ω に含まれることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hsub := TextII.adjoinZeroSubset {z} {s} {I} {A} {hSub}`"
  have hsub := TextII.adjoinZeroSubset z s I A hSub
  Hint (strict := true) "第29問に 1 の所属と後者に関する仮定を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`have hind := TextII.adjoinZeroInductive {z} {s} {A} {h1} {hStep}`"
  have hind := TextII.adjoinZeroInductive z s A h1 hStep
  Hint (strict := true) "第21問を使って、0 を補った集合が ω に一致することを記録します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := TextII.omegaInductionSet {z} {s} {I} _ {hI} {hsub} {hind}`"
  have heq := TextII.omegaInductionSet z s I _ hI hsub hind
  Hint "今度はもとの集合と正の部分について、両方向の包含を示します。"
  Hint (hidden := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint "`{A}` から正の部分への包含は仮定です。"
  Hint (hidden := true) "入力例　`exact {hSub}`"
  exact hSub
  Hint "逆向きでは正の部分の元を取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "差集合の条件から ω への所属だけを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hxO : {x} ∈ TextII.omegaOf {z} {s} {I} := {hx}.1`"
  have hxO : x ∈ TextII.omegaOf z s I := hx.1
  Hint "先に得た等号を逆向きに使い、0 を補った集合への所属に直します。"
  Hint (hidden := true) "入力例　`rw [← {heq}] at {hxO}`"
  rw [← heq] at hxO
  Hint "もとの集合と追加した 0 の場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {hxO} with ha | hz`"
  rcases hxO with ha | hz
  Hint "もとの集合への所属をそのまま使います。"
  Hint (hidden := true) "入力例　`exact {ha}`"
  exact ha
  Hint "追加した 0 の場合は、正の部分から 0 を除いたことと矛盾します。"
  Hint (hidden := true) "入力例　`exact False.elim ({hx}.2 {hz})`"
  exact False.elim (hx.2 hz)

NewTheorem TextII.positiveInductionSet
DisabledTheorem TextII.positiveInductionSet

Conclusion "
### 紙の証明
`A` に 0 を加えると、第28問により ω の部分集合で、第29問により帰納的です。第21問から、この集合は ω と一致します。正の部分の元は追加した 0 とは異なるので、必ず `A` に入ります。逆の包含は仮定のとおりですから、`A` は正の部分全体です。
"
