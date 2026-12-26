import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 9
Title "グラフそのものはどの冪集合の元か"

Introduction "
第8問ではグラフ上の一点を見ました。グラフ全体を一つの元として見ると、直積型の全体集合の冪集合に入るのはなぜでしょうか。
"

/-- グラフそのものはどの冪集合の元か。 -/
Statement {α β : Type*} (f : α → β) : TextII.graphOf f ∈ Set.powerset (Set.univ : Set (α × β)) := by
  Hint "冪集合への所属を包含と読み、グラフに属する組を一つ取りましょう。"
  Hint (hidden := true) "入力例　`intro p hp`"
  intro p hp
  Hint "`{p}` の型が `{α} × {β}` だと分かっています。どの元も `Set.univ` に属するという定理を使いましょう。"
  Hint (hidden := true) "入力例　`exact Set.mem_univ {p}`"
  exact Set.mem_univ p

Conclusion "
### 証明を振り返る
`Set.mem_univ p` は、直積型のどの組にも使えます。グラフの方程式を証明する仮定 `hp` は不要です。ここではグラフが直積の部分集合であることだけを使いました。
"
