import Game.Topics.Maps

World "Maps"
Level 3
Title "写像のグラフの所属条件"

Introduction "graphOf f は第一成分 a と第二成分 f a が対応する順序対の集合です。第10ワールドの二項関係の具体例です。"

/-- 写像のグラフの所属条件。表示された命題を証明してください。 -/
Statement {α β : Type*} (f : α → β) (a : α) (b : β) : (a, b) ∈ TextII.graphOf f ↔ f a = b := by
  Hint "グラフの定義から両辺は同じ命題です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.graphOf

Conclusion "グラフに属することは出力が一致することです。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 グラフの定義から両辺は同じ命題です。 Lean：`rfl`"
