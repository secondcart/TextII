import Game.Topics.Maps

World "Maps"
Level 3
Title "写像のグラフの所属条件"

Introduction "
第10回で扱う二項関係と同じように、写像の対応も順序対の集合で表せます。これを写像のグラフといいます。`f : α → β` のグラフに `(a, b)` が入るには、入力 a と出力 b の間にどんな等式が必要でしょうか。
"

/-- 写像のグラフの所属条件。 -/
Statement {α β : Type*} (f : α → β) (a : α) (b : β) : (a, b) ∈ TextII.graphOf f ↔ f a = b := by
  Hint "グラフの定義で第一成分に {a}、第二成分に {b} を入れると、右辺とどこが違いますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.graphOf

Conclusion "
### 証明を振り返る
グラフの点 (x, y) は入力 x とその出力を組にしたものです。所属を確かめるには y が f x に等しいかを調べれば十分です。
"
