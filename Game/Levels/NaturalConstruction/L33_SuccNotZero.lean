import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 33
Title "Peanoの性質：後者は0にならない"

Introduction "Peanoの性質：後者は0にならない。仮定と証明目標を確認しましょう。"

/-- Peanoの性質：後者は0にならない。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  Hint "後者が0に等しいと仮定します。"
  intro h
  Hint "集合自身は後者に属します。"
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  Hint "後者を0に置き換えます。"
  rw [h] at hx
  Hint "0には元がないため矛盾します。"
  exact hz x hx

NewTheorem TextII.natSuccessor

Conclusion "Peanoの性質：後者は0にならないを証明できました。"
