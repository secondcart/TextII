import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 24
Title "数学的帰納法を最小性から導く"

Introduction "
性質 P の成り立つ自然数を集めます。基底と帰納段階を示せばこの集合が帰納的になるので、ω の最小性が使えます。

分出に対応する部分集合を作り、その帰納性を証明して ω の最小性を利用します。
"

/-- 数学的帰納法を最小性から導く。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : ∀ n ∈ TextII.omegaOf z s I, P n := by
  Hint (strict := true) "まず候補の集合が自然数全体に含まれることを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`have hsub := TextII.omegaPredicateSubset {z} {s} {I} {P}`"
  have hsub := TextII.omegaPredicateSubset z s I P
  Hint (strict := true) "次に、候補が初期条件を満たし後者で閉じていることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hind := TextII.omegaPredicateInductive {z} {s} {I} {P} {h0} {hStep}`"
  have hind := TextII.omegaPredicateInductive z s I P h0 hStep
  Hint (strict := true) "帰納的な部分集合は全体に一致するという結果を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := TextII.omegaInductionSet {z} {s} {I} _ {hI} {hsub} {hind}`"
  have heq := TextII.omegaInductionSet z s I _ hI hsub hind
  Hint (strict := true) "任意の ω の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro n hn`"
  intro n hn
  Hint (strict := true) "集合の等号を逆向きに使い {P} を満たす集合への所属を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {heq}] at {hn}`"
  rw [← heq] at hn
  Hint (strict := true) "所属条件の第二成分が {P} {n} です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn}.2`"
  exact hn.2

NewTheorem TextII.omegaPredicateInductive

Conclusion "
### 証明を振り返る
P を満たす ω の元を集めた集合が帰納的なら、ω の最小性から ω の全要素がそこに入ります。これが性質についての数学的帰納法です。
"
