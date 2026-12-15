import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 29
Title "1からの帰納法：0を追加した集合は帰納的"

Introduction "1からの帰納法：0を追加した集合は帰納的。仮定と証明目標を確認しましょう。"

/-- 1からの帰納法：0を追加した集合は帰納的。 -/
Statement {U : Type*} (z : U) (s : U → U) (A : Set U) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : TextII.IsInductiveSet z s (TextII.adjoinZero z A) := by
  Hint "0の所属と後者の閉性を証明します。"
  constructor
  Hint "追加した0は集合に属します。"
  exact Or.inr rfl
  Hint "0を加えた集合の元を取ります。"
  intro n hn
  Hint "A の元の場合と0の場合に分けます。"
  rcases hn with ha | heq
  Hint "A の元なら後者も A に属します。"
  exact Or.inl (hStep n ha)
  Hint "0の場合は後者が1となります。"
  rw [heq]
  Hint "1は A に属するという仮定を使います。"
  exact Or.inl h1

NewTheorem TextII.adjoinZeroSubset

Conclusion "1からの帰納法：0を追加した集合は帰納的を証明できました。"
