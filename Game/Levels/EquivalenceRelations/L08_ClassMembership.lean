import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 8
Title "同値類への所属の定義"

Introduction "
代表元 a を固定します。`eqClass R a` は a と関係 R で結ばれる x の集合です。集合に属するという言葉を関係の言葉に直しましょう。
"

/-- 同値類への所属の定義。 -/
Statement {α : Type*} (R : α → α → Prop) (a x : α) : x ∈ TextII.eqClass R a ↔ R x a := by
  Hint (strict := true) "左辺と右辺は定義上同じ命題です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.eqClass

Conclusion "
### 紙の証明
定義によって x が a の類に属することと R x a は同じ条件です。この読み替え自体には反射性さえ要りません。次問から使う `TextII.mem_eqClass` がこの読み替えです。
"
