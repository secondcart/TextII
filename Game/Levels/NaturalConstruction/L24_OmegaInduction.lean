import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 24
Title "ω の最小性から数学的帰納法を導く"

Introduction "
基底と帰納段階を確かめるだけで、なぜすべての `n ∈ ω` について `P n` が言えるのでしょうか。第21〜23問をつなげて説明しましょう。
"

/-- ω の最小性から数学的帰納法を導く。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : ∀ n ∈ TextII.omegaOf z s I, P n := by
  Hint (strict := true) "第22問で、`{P}` を満たす元を集めた集合の包含を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hsub := TextII.omegaPredicateSubset {z} {s} {I} {P}`"
  have hsub := TextII.omegaPredicateSubset z s I P
  Hint (strict := true) "第23問に基底と帰納段階を渡して、同じ集合の帰納性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hind := TextII.omegaPredicateInductive {z} {s} {I} {P} {h0} {hStep}`"
  have hind := TextII.omegaPredicateInductive z s I P h0 hStep
  Hint (strict := true) "第21問に二つの結果を渡し、絞った集合と ω の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := TextII.omegaInductionSet {z} {s} {I} _ {hI} {hsub} {hind}`"
  have heq := TextII.omegaInductionSet z s I _ hI hsub hind
  Hint "任意の元と ω への所属を受け取ります。"
  Hint (hidden := true) "入力例　`intro n hn`"
  intro n hn
  Hint "集合の等号を逆向きに使い、仮定の所属先を絞った集合に替えます。"
  Hint (hidden := true) "入力例　`rw [← {heq}] at {hn}`"
  rw [← heq] at hn
  Hint "新しい所属の第二成分が `{P} {n}` です。"
  Hint (hidden := true) "入力例　`exact {hn}.2`"
  exact hn.2

NewTheorem TextII.omegaInduction
DisabledTheorem TextII.omegaInduction

Conclusion "
### 証明を振り返る
`P` を満たす ω の元を集めた集合は、ω の帰納的部分集合です。第21問によりそれは ω と一致します。したがって、どの `n ∈ ω` も `P n` を満たします。帰納法の根拠はここでは ω の最小性です。
"
