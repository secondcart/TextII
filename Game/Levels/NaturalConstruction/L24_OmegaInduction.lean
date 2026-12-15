import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 24
Title "数学的帰納法を最小性から導く"

Introduction "分出に対応する部分集合を作り、その帰納性を証明して ω の最小性を利用します。"

/-- 数学的帰納法を最小性から導く。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : ∀ n ∈ TextII.omegaOf z s I, P n := by
  Hint "性質 P を満たす集合は帰納的で ω の部分集合なので ω と等しくなります。"
  have heq : TextII.omegaPredicate z s I P = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.omegaPredicate z s I P) hI (TextII.omegaPredicateSubset z s I P) (TextII.omegaPredicateInductive z s I P h0 hStep)
  Hint "任意の ω の元を取ります。"
  intro n hn
  Hint "集合の等号を逆向きに使い P を満たす集合への所属を得ます。"
  rw [← heq] at hn
  Hint "所属条件の第二成分が P n です。"
  exact hn.2

NewTheorem TextII.omegaPredicateInductive

Conclusion "数学的帰納法を最小性から導くを証明できました。"
