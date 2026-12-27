import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 28
Title "1 からの帰納法に向けて 0 を補う"

Introduction "
1 から始めたいときにも、第21問の 0 からの議論を使えますか。まず、正の部分の中の集合 `A` に 0 を加えてみます。

`TextII.positivePart z s I` は ω から `z` を除いた集合、`TextII.adjoinZero z A` は `A` に `z` を加えた集合です。
"

/-- 1 からの帰納法に向けて 0 を補う。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) : TextII.adjoinZero z A ⊆ TextII.omegaOf z s I := by
  Hint "0 を加えた集合への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "もとの集合から来た場合と、追加した 0 の場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {hx} with ha | heq`"
  rcases hx with ha | heq
  Hint "`{hSub}` で正の部分に移し、差集合への所属の第一成分を取ります。"
  Hint (hidden := true) "入力例　`exact ({hSub} {ha}).1`"
  exact (hSub ha).1
  Hint "0 の場合には、等式で対象を書き換えます。"
  Hint (hidden := true) "入力例　`rw [{heq}]`"
  rw [heq]
  Hint "第13問を使うと、出発点の所属を示せます。"
  Hint (hidden := true) "入力例　`exact TextII.omegaZero {z} {s} {I}`"
  exact TextII.omegaZero z s I

NewDefinition TextII.positivePart TextII.adjoinZero
NewTheorem TextII.adjoinZeroSubset
DisabledTheorem TextII.adjoinZeroSubset

Conclusion "
### 証明を振り返る
`A` の元は正の部分に属するので、もともと ω に入ります。追加した 0 も第13問から ω に入ります。したがって 0 を補った集合も ω の部分集合です。
"
