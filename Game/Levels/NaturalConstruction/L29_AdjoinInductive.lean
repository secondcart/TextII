import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 29
Title "1からの帰納法：0を追加した集合は帰納的"

Introduction "
1 から始める帰納法を 0 から始める形に戻すため、考えている集合に 0 を一時的に加えます。最後に 0 が入っていないという条件を使います。

ここで示すのは `TextII.IsInductiveSet z s (TextII.adjoinZero z A)` です。
"

/-- 1からの帰納法：0を追加した集合は帰納的。 -/
Statement {U : Type*} (z : U) (s : U → U) (A : Set U) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : TextII.IsInductiveSet z s (TextII.adjoinZero z A) := by
  Hint (strict := true) "0の所属と後者の閉性を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "追加した0は集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inr rfl`"
  exact Or.inr rfl
  Hint (strict := true) "0を加えた集合の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro n hn`"
  intro n hn
  Hint (strict := true) "{A} の元の場合と0の場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hn} with ha | heq`"
  rcases hn with ha | heq
  Hint (strict := true) "{A} の元なら後者も {A} に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl ({hStep} {n} {ha})`"
  exact Or.inl (hStep n ha)
  Hint (strict := true) "0の場合は後者が1となります。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{heq}]`"
  rw [heq]
  Hint (strict := true) "1は {A} に属するという仮定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl {h1}`"
  exact Or.inl h1

NewTheorem TextII.adjoinZeroSubset

Conclusion "
### 証明を振り返る
追加した 0 の後者は仮定にある 1 です。A の元の後者は A に残るため、0 を加えた集合は帰納的になります。
"
