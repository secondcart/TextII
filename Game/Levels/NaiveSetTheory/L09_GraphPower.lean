import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 9
Title "グラフは直積の冪集合の元"

Introduction "
写像をグラフとして扱えば、直積の冪集合から条件を満たす候補を選ぶという集合論的な構成につながります。ここでは Lean の型と既存の関数を使います。
"

/-- グラフは直積の冪集合の元。 -/
Statement {α β : Type*} (f : α → β) : TextII.graphOf f ∈ Set.powerset (Set.univ : Set (α × β)) := by
  Hint (strict := true) "グラフに属する順序対を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro p hp`"
  intro p hp
  Hint (strict := true) "型 {α} × {β} の全体集合に属することは定義上 True です。"
  Hint (hidden := true) (strict := true) "入力例　`exact True.intro`"
  exact True.intro

Conclusion "
### 証明を振り返る
グラフの各点は入力の型と出力の型の直積に属します。この包含を冪集合の言葉に直すと、グラフ自身が冪集合の一つの元になります。
"
