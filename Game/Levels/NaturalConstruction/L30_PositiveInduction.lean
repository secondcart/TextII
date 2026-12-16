import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 30
Title "演習25.1(5)：1から始まる数学的帰納法"

Introduction "A に0を加えた集合が ω であることを示し、0を除いて A と正の部分の一致を証明します。"

/-- 演習25.1(5)：1から始まる数学的帰納法。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : A = TextII.positivePart z s I := by
  Hint (strict := true) "0を加えた集合に0からの帰納法を適用します。"
  Hint (hidden := true) "入力例：`have heq : TextII.adjoinZero z A = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.adjoinZero z A) hI (TextII.adjoinZeroSubset z s I A hSub) (TextII.adjoinZeroInductive z s A h1 hStep)`。変数名は画面に合わせてください。"
  have heq : TextII.adjoinZero z A = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.adjoinZero z A) hI (TextII.adjoinZeroSubset z s I A hSub) (TextII.adjoinZeroInductive z s A h1 hStep)
  Hint "相互包含を示します。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm
  Hint "順方向は仮定です。"
  Hint (hidden := true) "入力例：`exact hSub`。変数名は画面に合わせてください。"
  exact hSub
  Hint "正の部分の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint (strict := true) "正の部分は ω に含まれます。"
  Hint (hidden := true) "入力例：`have hxO : x ∈ TextII.omegaOf z s I := hx.1`。変数名は画面に合わせてください。"
  have hxO : x ∈ TextII.omegaOf z s I := hx.1
  Hint "0を加えた集合への所属に変換します。"
  Hint (hidden := true) "入力例：`rw [← heq] at hxO`。変数名は画面に合わせてください。"
  rw [← heq] at hxO
  Hint "A の元である場合と0の場合に分けます。"
  Hint (hidden := true) "入力例：`rcases hxO with ha | hz`。変数名は画面に合わせてください。"
  rcases hxO with ha | hz
  Hint "A の元なら結論そのものです。"
  Hint (hidden := true) "入力例：`exact ha`。変数名は画面に合わせてください。"
  exact ha
  Hint "正の部分には0が含まれないため矛盾します。"
  Hint (hidden := true) "入力例：`exact False.elim (hx.2 hz)`。変数名は画面に合わせてください。"
  exact False.elim (hx.2 hz)

NewTheorem TextII.adjoinZeroInductive

Conclusion "演習25.1(5)：1から始まる数学的帰納法を証明できました。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 0を加えた集合に0からの帰納法を適用します。 Lean：`have heq : TextII.adjoinZero z A = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.adjoinZero z A) hI (TextII.adjoinZeroSubset z s I A hSub) (TextII.adjoinZeroInductive z s A h1 hStep)`\n2. 結論を導く定理の前提を新たな目標とする。 相互包含を示します。 Lean：`apply Set.Subset.antisymm`\n3. 得られた証明を現在の結論に適用する。 順方向は仮定です。 Lean：`exact hSub`\n4. 仮定を置くか、任意の対象を固定する。 正の部分の任意の元を取ります。 Lean：`intro x hx`\n5. 後で利用する中間結果を証明する。 正の部分は ω に含まれます。 Lean：`have hxO : x ∈ TextII.omegaOf z s I := hx.1`\n6. 等式または同値を用いて書き換える。 0を加えた集合への所属に変換します。 Lean：`rw [← heq] at hxO`\n7. 仮定を分解し、必要な証人や条件を取り出す。 A の元である場合と0の場合に分けます。 Lean：`rcases hxO with ha | hz`\n8. 得られた証明を現在の結論に適用する。 A の元なら結論そのものです。 Lean：`exact ha`\n9. 得られた証明を現在の結論に適用する。 正の部分には0が含まれないため矛盾します。 Lean：`exact False.elim (hx.2 hz)`"
