import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 24
Title "数学的帰納法を最小性から導く"

Introduction "分出に対応する部分集合を作り、その帰納性を証明して ω の最小性を利用します。"

/-- 数学的帰納法を最小性から導く。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : ∀ n ∈ TextII.omegaOf z s I, P n := by
  Hint (strict := true) "性質 P を満たす集合は帰納的で ω の部分集合なので ω と等しくなります。"
  Hint (hidden := true) "入力例：`have heq : TextII.omegaPredicate z s I P = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.omegaPredicate z s I P) hI (TextII.omegaPredicateSubset z s I P) (TextII.omegaPredicateInductive z s I P h0 hStep)`。変数名は画面に合わせてください。"
  have heq : TextII.omegaPredicate z s I P = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.omegaPredicate z s I P) hI (TextII.omegaPredicateSubset z s I P) (TextII.omegaPredicateInductive z s I P h0 hStep)
  Hint "任意の ω の元を取ります。"
  Hint (hidden := true) "入力例：`intro n hn`。変数名は画面に合わせてください。"
  intro n hn
  Hint "集合の等号を逆向きに使い P を満たす集合への所属を得ます。"
  Hint (hidden := true) "入力例：`rw [← heq] at hn`。変数名は画面に合わせてください。"
  rw [← heq] at hn
  Hint "所属条件の第二成分が P n です。"
  Hint (hidden := true) "入力例：`exact hn.2`。変数名は画面に合わせてください。"
  exact hn.2

NewTheorem TextII.omegaPredicateInductive

Conclusion "数学的帰納法を最小性から導くを証明できました。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 性質 P を満たす集合は帰納的で ω の部分集合なので ω と等しくなります。 Lean：`have heq : TextII.omegaPredicate z s I P = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.omegaPredicate z s I P) hI (TextII.omegaPredicateSubset z s I P) (TextII.omegaPredicateInductive z s I P h0 hStep)`\n2. 仮定を置くか、任意の対象を固定する。 任意の ω の元を取ります。 Lean：`intro n hn`\n3. 等式または同値を用いて書き換える。 集合の等号を逆向きに使い P を満たす集合への所属を得ます。 Lean：`rw [← heq] at hn`\n4. 得られた証明を現在の結論に適用する。 所属条件の第二成分が P n です。 Lean：`exact hn.2`"
