import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 16
Title "ω は出発点 I の部分集合"

Introduction "
帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。
"

/-- ω は出発点 I の部分集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  Hint (strict := true) "ω の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "{I} 自身が候補に含まれることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_sInter.mp {hx} {I} (TextII.inductiveCandidate {z} {s} {I} {hI})`"
  exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)

NewTheorem TextII.omegaInductive

Conclusion "
### 証明を振り返る
I 自身が共通部分を取る候補の一つです。ω の元はすべての候補に入るため、特に I にも入ります。
"
