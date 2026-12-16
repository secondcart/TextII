import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 15
Title "ω 自身は帰納的集合"

Introduction "
帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

ここで示すのは `TextII.IsInductiveSet z s (TextII.omegaOf z s I)` です。
"

/-- ω 自身は帰納的集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) : TextII.IsInductiveSet z s (TextII.omegaOf z s I) := by
  Hint (strict := true) "0の所属と後者への閉性を示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `{z} ∈ TextII.omegaOf {z} {s} {I}` です。0の所属は証明済みです。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.omegaZero {z} {s} {I}`"
  exact TextII.omegaZero z s I
  Hint (strict := true) "任意の ω の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "後者についての閉性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.omegaSucc {z} {s} {I} {x} {hx}`"
  exact TextII.omegaSucc z s I x hx

NewTheorem TextII.omegaSucc

Conclusion "
### 証明を振り返る
0 が入ることと、後者を取っても外に出ないことを示せたので、共通部分として作った ω 自身が帰納的です。
"
