import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 8
Title "同値類への所属の定義"

Introduction "
代表元 a を固定すると、a と同値な元を一つの集合にまとめられます。`TextII.eqClass R a` の所属条件では、x と a のどちらが関係 R の最初の引数でしょうか。
"

/-- 同値類への所属の定義。 -/
Statement {α : Type*} (R : α → α → Prop) (a x : α) : x ∈ TextII.eqClass R a ↔ R x a := by
  Hint "代表元を固定すると、左辺の集合への所属条件は定義だけで右辺に一致しますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.eqClass

Conclusion "
### 紙の証明
定義によって x が a の類に属することと R x a は同じ条件です。この読み替え自体には反射性さえ要りません。次問から使う `TextII.mem_eqClass` がこの読み替えです。
"
