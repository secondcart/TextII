import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 3
Title "対角集合への所属条件"

Introduction "
`f : α → Set α` を表にして、行 `a` と列 `x` の交点に「`x ∈ f a` か」を書きます。行と列が同じ `a` の位置には、どんな命題が来ますか。

その位置の答えを各行で反転し、所属する側になった元を集めた集合を `D = TextII.cantorDiagonal f` と呼びます。
"

/-- 対角集合への所属条件。 -/
Statement {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  Hint "`TextII.cantorDiagonal` の定義を読むと、左辺が表す条件は右辺そのものです。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.cantorDiagonal

Conclusion "
### 証明を振り返る
対角成分は `a ∈ f a` です。これを反転した `a ∉ f a` が、ちょうど `a ∈ D` の条件です。所属を否定するだけで集合を定義でき、各成分の真偽をあらかじめ判定する必要はありません。
"
