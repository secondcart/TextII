import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 14
Title "ω は後者について閉じている"

Introduction "
帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

全候補に後者が属することを示します。
"

/-- ω は後者について閉じている。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) (hx : x ∈ TextII.omegaOf z s I) : s x ∈ TextII.omegaOf z s I := by
  Hint (strict := true) "全候補に後者が属することを示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.memOmega {z} {s} {I} ({s} {x})).mpr`"
  apply (TextII.memOmega z s I (s x)).mpr
  Hint (strict := true) "任意の帰納的部分集合を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro J hJI hJ`"
  intro J hJI hJ
  Hint (strict := true) "共通部分の元は {J} にも属します。途中で使う `{x} ∈ {J}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hxJ : {x} ∈ {J} := (TextII.memOmega {z} {s} {I} {x}).mp {hx} {J} {hJI} {hJ}`"
  have hxJ : x ∈ J := (TextII.memOmega z s I x).mp hx J hJI hJ
  Hint (strict := true) "目標は `{s} {x} ∈ {J}` です。{J} の帰納性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hJ}.2 {x} {hxJ}`"
  exact hJ.2 x hxJ

NewTheorem TextII.omegaZero

Conclusion "
### 証明を振り返る
x が ω に入ればすべての候補に属します。各候補が後者を含むため、x の後者もすべてに共通し ω に入ります。
"
