import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 28
Title "1からの帰納法：0を追加しても ω の部分集合"

Introduction "
1 から始める帰納法を 0 から始める形に戻すため、考えている集合に 0 を一時的に加えます。最後に 0 が入っていないという条件を使います。

元の集合 A に属する場合と0の場合に分けます。
"

/-- 1からの帰納法：0を追加しても ω の部分集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) : TextII.adjoinZero z A ⊆ TextII.omegaOf z s I := by
  Hint (strict := true) "0を加えた集合の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "元の集合 {A} に属する場合と0の場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with ha | heq`"
  rcases hx with ha | heq
  Hint (strict := true) "{A} の元は正の部分に属するので ω に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hSub} {ha}).1`"
  exact (hSub ha).1
  Hint (strict := true) "0に等しい場合は0に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{heq}]`"
  rw [heq]
  Hint (strict := true) "目標は `{z} ∈ TextII.omegaOf {z} {s} {I}` です。ω は0を含みます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.omegaZero {z} {s} {I}`"
  exact TextII.omegaZero z s I

NewDefinition TextII.positivePart TextII.adjoinZero
NewTheorem TextII.omegaMembers

Conclusion "
### 証明を振り返る
正の部分から選んだ集合 A も、追加する 0 も ω の中にあります。したがって A に 0 を加えても ω の外には出ません。
"
