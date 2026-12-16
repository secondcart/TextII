import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 21
Title "最小性から集合の形の数学的帰納法"

Introduction "ここでは Lean の自然数の帰納法を使いません。最小の帰納的集合という性質から帰納原理そのものを導きます。"

/-- 最小性から集合の形の数学的帰納法。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hI : TextII.IsInductiveSet z s I) (hSub : A ⊆ TextII.omegaOf z s I) (hA : TextII.IsInductiveSet z s A) : A = TextII.omegaOf z s I := by
  Hint "互いに部分集合であることを示します。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm
  Hint "A が ω の部分集合であることは仮定です。"
  Hint (hidden := true) "入力例：`exact hSub`。変数名は画面に合わせてください。"
  exact hSub
  Hint "逆方向は ω の最小性から従います。"
  Hint (hidden := true) "入力例：`exact TextII.omegaSubsetAny z s I A hI hA`。変数名は画面に合わせてください。"
  exact TextII.omegaSubsetAny z s I A hI hA

NewTheorem TextII.omegaIndependent

Conclusion "最小性から集合の形の数学的帰納法を証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 互いに部分集合であることを示します。 Lean：`apply Set.Subset.antisymm`\n2. 得られた証明を現在の結論に適用する。 A が ω の部分集合であることは仮定です。 Lean：`exact hSub`\n3. 得られた証明を現在の結論に適用する。 逆方向は ω の最小性から従います。 Lean：`exact TextII.omegaSubsetAny z s I A hI hA`"
