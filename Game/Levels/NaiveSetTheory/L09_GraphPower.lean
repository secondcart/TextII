import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 9
Title "グラフは直積の冪集合の元"

Introduction "写像をグラフとして扱えば、直積の冪集合から条件を満たす候補を選ぶという集合論的な構成につながります。ここでは Lean の型と既存の関数を使います。"

/-- グラフは直積の冪集合の元。 -/
Statement {α β : Type*} (f : α → β) : TextII.graphOf f ∈ Set.powerset (Set.univ : Set (α × β)) := by
  Hint "冪集合への所属を部分集合の条件に直します。"
  Hint (hidden := true) "入力例：`change TextII.graphOf f ⊆ (Set.univ : Set (α × β))`。変数名は画面に合わせてください。"
  change TextII.graphOf f ⊆ (Set.univ : Set (α × β))
  Hint "グラフに属する順序対を取ります。"
  Hint (hidden := true) "入力例：`intro p hp`。変数名は画面に合わせてください。"
  intro p hp
  Hint "型 α × β の全体集合に属することは定義上 True です。"
  Hint (hidden := true) "入力例：`exact True.intro`。変数名は画面に合わせてください。"
  exact True.intro


Conclusion "グラフは直積の冪集合の元を証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 冪集合への所属を部分集合の条件に直します。 Lean：`change TextII.graphOf f ⊆ (Set.univ : Set (α × β))`\n2. 仮定を置くか、任意の対象を固定する。 グラフに属する順序対を取ります。 Lean：`intro p hp`\n3. 得られた証明を現在の結論に適用する。 型 α × β の全体集合に属することは定義上 True です。 Lean：`exact True.intro`"
