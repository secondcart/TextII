import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 21
Title "最小性から集合の形の数学的帰納法"

Introduction "
ここでは Lean の自然数の帰納法を使いません。最小の帰納的集合という性質から帰納原理そのものを導きます。
"

/-- 最小性から集合の形の数学的帰納法。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hI : TextII.IsInductiveSet z s I) (hSub : A ⊆ TextII.omegaOf z s I) (hA : TextII.IsInductiveSet z s A) : A = TextII.omegaOf z s I := by
  Hint (strict := true) "互いに部分集合であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint (strict := true) "{A} が ω の部分集合であることは仮定です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hSub}`"
  exact hSub
  Hint (strict := true) "逆方向は ω の最小性から従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.omegaSubsetAny {z} {s} {I} {A} {hI} {hA}`"
  exact TextII.omegaSubsetAny z s I A hI hA

NewTheorem TextII.omegaIndependent

Conclusion "
### 証明を振り返る
A が ω の帰納的な部分集合なら、最小性から逆向きの包含 ω ⊆ A も成立します。したがって A は ω 全体に一致します。
"
