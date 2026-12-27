import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 22
Title "性質 P を満たす ω の元を集める"

Introduction "
第21問を使って「ω のすべての元で `P` が成り立つ」と証明したいとします。`P` を満たす元だけを集めた集合はどこに含まれますか。

`TextII.omegaPredicate z s I P` は `{n | n ∈ TextII.omegaOf z s I ∧ P n}` のことです。
"

/-- 性質 P を満たす ω の元を集める。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  Hint "`{P}` で絞った集合から、元と所属の証明を受け取ります。"
  Hint (hidden := true) "入力例　`intro n hn`"
  intro n hn
  Hint "二つの条件のうち、性質で絞る前から必要だった条件を取り出します。"
  Hint (hidden := true) "入力例　`exact {hn}.1`"
  exact hn.1

NewDefinition TextII.omegaPredicate
NewTheorem TextII.omegaPredicateSubset
DisabledTheorem TextII.omegaPredicateSubset

Conclusion "
### 証明を振り返る
`P` で絞った集合への所属は、ω への所属と `P n` の組です。第一成分から包含が得られました。ここでは `P` の具体的な内容は使いません。
"
