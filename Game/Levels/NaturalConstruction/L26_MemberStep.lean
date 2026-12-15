import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 26
Title "演習25.1(4)準備：後者の元も ω に属する"

Introduction "演習25.1(4)準備：後者の元も ω に属する。仮定と証明目標を確認しましょう。"

/-- 演習25.1(4)準備：後者の元も ω に属する。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hs : TextII.SuccMapSpec E s) (n : U) (hn : n ∈ TextII.omegaOf z s I) (ih : ∀ x : U, E x n → x ∈ TextII.omegaOf z s I) : ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I := by
  Hint "後者の任意の元を取ります。"
  intro x hx
  Hint "元の集合の元か元の集合自身かに分けます。"
  rcases (hs n x).mp hx with hm | heq
  Hint "元の集合の元の場合は帰納法の仮定を使います。"
  exact ih x hm
  Hint "集合自身に等しい場合は n に置き換えます。"
  rw [heq]
  Hint "n は ω に属すると仮定されています。"
  exact hn

NewTheorem TextII.omegaMembersBase

Conclusion "演習25.1(4)準備：後者の元も ω に属するを証明できました。"
