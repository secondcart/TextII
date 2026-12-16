import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 13
Title "ω は0を含む"

Introduction "
帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

ここで示すのは `z ∈ TextII.omegaOf z s I` です。
"

/-- ω は0を含む。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  Hint (strict := true) "全候補への所属を示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.memOmega {z} {s} {I} {z}).mpr`"
  apply (TextII.memOmega z s I z).mpr
  Hint (strict := true) "任意の帰納的部分集合を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro J hJI hJ`"
  intro J hJI hJ
  Hint (strict := true) "すべての帰納的集合は0を含みます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hJ}.1`"
  exact hJ.1

NewTheorem TextII.memOmega

Conclusion "
### 証明を振り返る
帰納的な候補はどれも 0 を含みます。すべてに共通する元である 0 は、それらの共通部分 ω にも属します。
"
