import Game.Topics.Maps

World "Maps"
Level 3
Title "写像のグラフの所属条件"

Introduction "
graphOf f は第一成分 a と第二成分 f a が対応する順序対の集合です。第10ワールドの二項関係の具体例です。
"

/-- 写像のグラフの所属条件。 -/
Statement {α β : Type*} (f : α → β) (a : α) (b : β) : (a, b) ∈ TextII.graphOf f ↔ f a = b := by
  Hint (strict := true) "グラフの定義から両辺は同じ命題です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.graphOf

Conclusion "
### 証明を振り返る
グラフの点 (x, y) は入力 x とその出力を組にしたものです。所属を確かめるには y が f x に等しいかを調べれば十分です。
"
