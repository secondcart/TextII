import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 23
Title "基底と帰納段階から集合の帰納性へ"

Introduction "
第22問の集合が帰納的になるには、`P` にどんな条件が必要でしょうか。`h0` を基底、`hStep` を帰納段階と呼びます。
"

/-- 基底と帰納段階から集合の帰納性へ。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  Hint "0 が入ることと、後者で閉じることに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第13問の結論と基底の仮定を組にします。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.omegaZero {z} {s} {I}, {h0}⟩`"
  exact ⟨TextII.omegaZero z s I, h0⟩
  Hint "`{P}` を満たす ω の元を一つ固定します。"
  Hint (hidden := true) "入力例　`intro n hn`"
  intro n hn
  Hint "第14問で後者の所属を、帰納段階で後者の性質を示します。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.omegaSucc {z} {s} {I} {n} {hn}.1, {hStep} {n} {hn}.1 {hn}.2⟩`"
  exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩

NewTheorem TextII.omegaPredicateInductive
DisabledTheorem TextII.omegaPredicateInductive

Conclusion "
### 証明を振り返る
0 は ω に属し、基底によって `P` を満たします。`n` が ω に属し `P n` を満たすなら、後者も ω に属し、帰納段階によって `P (s n)` が従います。したがって絞った集合は帰納的です。
"
