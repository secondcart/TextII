import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 19
Title "ω は任意の帰納的集合の部分集合"

Introduction "
K は I の部分集合とは限りません。I と K の共通部分を候補として用いることが核心です。
"

/-- ω は任意の帰納的集合の部分集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I ⊆ K := by
  Hint (strict := true) "ω の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "{I} と {K} の共通部分は {I} の部分集合です。"
  Hint (hidden := true) (strict := true) "入力例　`have hSub : {I} ∩ {K} ⊆ {I} := TextII.natInterSubset {I} {K}`"
  have hSub : I ∩ K ⊆ I := TextII.natInterSubset I K
  Hint (strict := true) "共通部分も帰納的です。途中で使う `TextII.IsInductiveSet {z} {s} ({I} ∩ {K})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hInd : TextII.IsInductiveSet {z} {s} ({I} ∩ {K}) := TextII.interInductive {z} {s} {I} {K} {hI} {hK}`"
  have hInd : TextII.IsInductiveSet z s (I ∩ K) := TextII.interInductive z s I K hI hK
  Hint (strict := true) "共通部分は ω を定める候補の一つです。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {x} ∈ {I} ∩ {K} := (TextII.memOmega {z} {s} {I} {x}).mp {hx} ({I} ∩ {K}) {hSub} {hInd}`"
  have h : x ∈ I ∩ K := (TextII.memOmega z s I x).mp hx (I ∩ K) hSub hInd
  Hint (strict := true) "したがって {x} は {K} に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.2`"
  exact h.2

NewTheorem TextII.natInterSubset

Conclusion "
### 証明を振り返る
任意の帰納的集合 K に対して I と K の共通部分を取ると、I 内の帰納的な候補になります。ω はこの候補に含まれるので K にも含まれます。
"
