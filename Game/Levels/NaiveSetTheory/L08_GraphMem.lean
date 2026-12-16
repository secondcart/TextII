import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 8
Title "写像のグラフへの所属"

Introduction "写像のグラフは直積の部分集合です。前に定義した graphOf を再利用します。"

/-- 写像のグラフへの所属。 -/
Statement {α β : Type*} (f : α → β) (x : α) : (x, f x) ∈ TextII.graphOf f := by
  Hint "第13ワールドの graphOf を展開すると f x = f x です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl


Conclusion "写像のグラフへの所属を証明できました。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 第13ワールドの graphOf を展開すると f x = f x です。 Lean：`rfl`"
