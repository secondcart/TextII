import Game.Topics.Relations

World "Relations"
Level 5
Title "命題関数から順序対の集合へ"

Introduction "setOfRelation R は R を満たす順序対すべてからなる集合です。"

/-- 命題関数から順序対の集合へ。表示された命題を証明してください。 -/
Statement {α β : Type*} (R : α → β → Prop) (a : α) (b : β) : (a, b) ∈ TextII.setOfRelation R ↔ R a b := by
  Hint "左辺は定義上 R a b です。 で同値を証明できます。"
  Hint (hidden := true) "左辺は定義上 R a b です。`rfl` で同値を証明できます。"
  rfl

NewDefinition TextII.setOfRelation

Conclusion "二つの表現は所属条件のレベルで一致します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Lean：`rfl`"
