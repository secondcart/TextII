import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 22
Title "性質 P を満たす ω の元を集める"

Introduction "
性質 P の成り立つ自然数を集めます。基底と帰納段階を示せばこの集合が帰納的になるので、ω の最小性が使えます。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。
"

/-- 性質 P を満たす ω の元を集める。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  Hint (strict := true) "性質 {P} を満たす ω の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro n hn`"
  intro n hn
  Hint (strict := true) "定義の第一条件から ω に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn}.1`"
  exact hn.1

NewDefinition TextII.omegaPredicate
NewTheorem TextII.omegaInductionSet

Conclusion "
### 証明を振り返る
ω の元のうち P を満たすものを集めます。この集合への所属には、自然数であることと P が真であることの二つの情報が含まれます。
"
