import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 25
Title "演習25.1(4)準備：0 の元はすべて ω に属する"

Introduction "演習25.1(4)準備：0 の元はすべて ω に属する。仮定と証明目標を確認しましょう。"

/-- 演習25.1(4)準備：0 の元はすべて ω に属する。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  Hint "0 の元を取ると仮定します。"
  intro x hx
  Hint "0 には元がないので矛盾から結論が従います。"
  exact False.elim (hz x hx)

NewTheorem TextII.omegaInduction

Conclusion "演習25.1(4)準備：0 の元はすべて ω に属するを証明できました。"
