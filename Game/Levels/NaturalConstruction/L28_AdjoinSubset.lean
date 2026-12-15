import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 28
Title "1からの帰納法：0を追加しても ω の部分集合"

Introduction "1からの帰納法：0を追加しても ω の部分集合。仮定と証明目標を確認しましょう。"

/-- 1からの帰納法：0を追加しても ω の部分集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) : TextII.adjoinZero z A ⊆ TextII.omegaOf z s I := by
  Hint "0を加えた集合の元を取ります。"
  intro x hx
  Hint "元の集合 A に属する場合と0の場合に分けます。"
  rcases hx with ha | heq
  Hint "A の元は正の部分に属するので ω に属します。"
  exact (hSub ha).1
  Hint "0に等しい場合は0に置き換えます。"
  rw [heq]
  Hint "ω は0を含みます。"
  exact TextII.omegaZero z s I

NewDefinition TextII.positivePart TextII.adjoinZero
NewTheorem TextII.omegaMembers

Conclusion "1からの帰納法：0を追加しても ω の部分集合を証明できました。"
