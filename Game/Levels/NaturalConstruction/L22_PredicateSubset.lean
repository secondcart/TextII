import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 22
Title "性質 P を満たす ω の元を集める"

Introduction "性質 P を満たす ω の元を集める。仮定と証明目標を確認しましょう。"

/-- 性質 P を満たす ω の元を集める。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  Hint "性質 P を満たす ω の元を取ります。"
  intro n hn
  Hint "定義の第一条件から ω に属します。"
  exact hn.1

NewDefinition TextII.omegaPredicate
NewTheorem TextII.omegaInductionSet

Conclusion "性質 P を満たす ω の元を集めるを証明できました。"
