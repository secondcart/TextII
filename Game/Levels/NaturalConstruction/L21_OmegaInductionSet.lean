import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 21
Title "ω の帰納的部分集合は ω に等しい"

Introduction "
ω からいくつかの元を取り除いても、0 が残り、後者に関する閉性も保てるでしょうか。
"

/-- ω の帰納的部分集合は ω に等しい。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hI : TextII.IsInductiveSet z s I) (hSub : A ⊆ TextII.omegaOf z s I) (hA : TextII.IsInductiveSet z s A) : A = TextII.omegaOf z s I := by
  Hint "等しいことを、左右それぞれからの包含に分けます。"
  Hint (hidden := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint "`{A}` から ω への向きは与えられています。"
  Hint (hidden := true) "入力例　`exact {hSub}`"
  exact hSub
  Hint "`{A}` の帰納性を使えば、第19問が逆の包含を与えます。"
  Hint (hidden := true) "入力例　`exact TextII.omegaSubsetAny {z} {s} {I} {A} {hI} {hA}`"
  exact TextII.omegaSubsetAny z s I A hI hA

NewTheorem TextII.omegaInductionSet
DisabledTheorem TextII.omegaInductionSet

Conclusion "
### 証明を振り返る
`A ⊆ ω` が帰納的なら、最小性から `ω ⊆ A` です。よって `A = ω` となります。これが数学的帰納法を集合の言葉で書いた形です。
"
