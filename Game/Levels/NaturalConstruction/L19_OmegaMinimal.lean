import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 19
Title "ω はどの帰納的集合にも含まれる"

Introduction "
`I` の外の元も含むかもしれない帰納的集合 `K` に、ω の元がすべて入ることをどう示しますか。

`K ⊆ I` は仮定されていません。第17・18問で調べた集合なら、`I` の中の候補として使えます。
"

/-- ω はどの帰納的集合にも含まれる。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I ⊆ K := by
  Hint "ω に属する元を固定して、その元が `{K}` に入ることを示します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "第18問で候補の包含条件を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hSub : {I} ∩ {K} ⊆ {I} := TextII.natInterSubset {I} {K}`"
  have hSub : I ∩ K ⊆ I := TextII.natInterSubset I K
  Hint (strict := true) "同じ候補の帰納性を第17問から得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hInd : TextII.IsInductiveSet {z} {s} ({I} ∩ {K}) := TextII.interInductive {z} {s} {I} {K} {hI} {hK}`"
  have hInd : TextII.IsInductiveSet z s (I ∩ K) := TextII.interInductive z s I K hI hK
  Hint (strict := true) "第12問にこの二条件を渡し、共通部分への所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {x} ∈ {I} ∩ {K} := (TextII.memOmega {z} {s} {I} {x}).mp {hx} ({I} ∩ {K}) {hSub} {hInd}`"
  have h : x ∈ I ∩ K := (TextII.memOmega z s I x).mp hx (I ∩ K) hSub hInd
  Hint "共通部分への所属のうち、右側を使います。"
  Hint (hidden := true) "入力例　`exact {h}.2`"
  exact h.2

NewTheorem TextII.omegaSubsetAny
DisabledTheorem TextII.omegaSubsetAny

Conclusion "
### 証明を振り返る
`I ∩ K` は `I` の中の帰納的部分集合です。したがって ω の元はすべて `I ∩ K` に入り、特に `K` に入ります。第15問の帰納性と合わせて、ω が最小の帰納的集合だと分かります。
"
