import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 30
Title "1から始まる数学的帰納法"

Introduction "
A に0を加えた集合が ω であることを示し、0を除いて A と正の部分の一致を証明します。
"

/-- 1から始まる数学的帰納法。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : A = TextII.positivePart z s I := by
  Hint (strict := true) "まず候補の集合が自然数全体に含まれることを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`have hsub := TextII.adjoinZeroSubset {z} {s} {I} {A} {hSub}`"
  have hsub := TextII.adjoinZeroSubset z s I A hSub
  Hint (strict := true) "次に、候補が初期条件を満たし後者で閉じていることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hind := TextII.adjoinZeroInductive {z} {s} {A} {h1} {hStep}`"
  have hind := TextII.adjoinZeroInductive z s A h1 hStep
  Hint (strict := true) "帰納的な部分集合は全体に一致するという結果を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := TextII.omegaInductionSet {z} {s} {I} _ {hI} {hsub} {hind}`"
  have heq := TextII.omegaInductionSet z s I _ hI hsub hind
  Hint (strict := true) "相互包含を示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint (strict := true) "目標は `{A} ⊆ TextII.positivePart {z} {s} {I}` です。順方向は仮定です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hSub}`"
  exact hSub
  Hint (strict := true) "正の部分の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "正の部分は ω に含まれます。途中で使う `{x} ∈ TextII.omegaOf {z} {s} {I}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hxO : {x} ∈ TextII.omegaOf {z} {s} {I} := {hx}.1`"
  have hxO : x ∈ TextII.omegaOf z s I := hx.1
  Hint (strict := true) "0を加えた集合への所属に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {heq}] at {hxO}`"
  rw [← heq] at hxO
  Hint (strict := true) "{A} の元である場合と0の場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hxO} with ha | hz`"
  rcases hxO with ha | hz
  Hint (strict := true) "{A} の元なら結論そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}`"
  exact ha
  Hint (strict := true) "正の部分には0が含まれないため矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim ({hx}.2 {hz})`"
  exact False.elim (hx.2 hz)

NewTheorem TextII.adjoinZeroInductive

Conclusion "
### 紙の証明
A に 0 を加える。0 の後者は仮定で A に入り、A の各元の後者も A に入るから、この集合は帰納的である。ω の部分集合でもあるので ω と一致する。両辺から 0 を除くと A は正の部分と一致する。
"
