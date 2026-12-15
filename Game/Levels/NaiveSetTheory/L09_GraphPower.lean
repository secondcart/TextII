import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 9
Title "グラフは直積の冪集合の元"

Introduction "写像をグラフとして扱えば、直積の冪集合から条件を満たす候補を選ぶという集合論的な構成につながります。ここでは Lean の型と既存の関数を使います。"

/-- グラフは直積の冪集合の元。 -/
Statement {α β : Type*} (f : α → β) : TextII.graphOf f ∈ Set.powerset (Set.univ : Set (α × β)) := by
  Hint "冪集合への所属を部分集合の条件に直します。"
  change TextII.graphOf f ⊆ (Set.univ : Set (α × β))
  Hint "グラフに属する順序対を取ります。"
  intro p hp
  Hint "型 α × β の全体集合に属することは定義上 True です。"
  exact True.intro


Conclusion "グラフは直積の冪集合の元を証明できました。"
