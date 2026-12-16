import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 17
Title "帰納的集合の共通部分も帰納的"

Introduction "
帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

ここで示すのは `TextII.IsInductiveSet z s (I ∩ K)` です。
"

/-- 帰納的集合の共通部分も帰納的。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  Hint (strict := true) "帰納性の二条件に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "0 は両方の集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hI}.1, {hK}.1⟩`"
  exact ⟨hI.1, hK.1⟩
  Hint (strict := true) "共通部分の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "両方の集合で後者についての閉性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hI}.2 {x} {hx}.1, {hK}.2 {x} {hx}.2⟩`"
  exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩

NewTheorem TextII.omegaSubsetI

Conclusion "
### 証明を振り返る
二つの帰納的集合にはともに 0 があります。両方にある元の後者もそれぞれに入るので、共通部分は帰納的です。
"
