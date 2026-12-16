import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 8
Title "写像のグラフへの所属"

Introduction "
関数 f のグラフを順序対の集合と見ます。どの直積の中に、何を満たす組だけを残せばよいでしょうか。

写像のグラフは直積の部分集合です。前に定義した graphOf を再利用します。
"

/-- 写像のグラフへの所属。 -/
Statement {α β : Type*} (f : α → β) (x : α) : (x, f x) ∈ TextII.graphOf f := by
  Hint (strict := true) "第13ワールドの graphOf を展開すると {f} {x} = {f} {x} です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
グラフを作るときは入力と出力の組を集め、第二成分が第一成分の行き先と一致する組だけを残します。
"
