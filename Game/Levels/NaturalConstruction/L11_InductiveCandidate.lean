import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 11
Title "出発点 I 自身も候補に含まれる"

Introduction "
帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

ここで示すのは `I ∈ TextII.inductiveSubsets z s I` です。
"

/-- 出発点 I 自身も候補に含まれる。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : I ∈ TextII.inductiveSubsets z s I := by
  Hint (strict := true) "部分集合の条件と帰納性に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{I} 自身への包含を示します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "目標は `{x} ∈ {I}` です。同じ集合への所属です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx
  Hint (strict := true) "{I} は帰納的と仮定されています。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hI}`"
  exact hI

NewDefinition TextII.inductiveSubsets
NewTheorem TextII.firstThreeNotInductive

Conclusion "
### 証明を振り返る
I は自分自身の部分集合であり、仮定から帰納的です。したがって共通部分を取る候補の族には I 自身が入っています。
"
