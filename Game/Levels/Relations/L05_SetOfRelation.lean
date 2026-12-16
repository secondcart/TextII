import Game.Topics.Relations

World "Relations"
Level 5
Title "命題関数から順序対の集合へ"

Introduction "
setOfRelation R は R を満たす順序対すべてからなる集合です。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。
"

/-- 命題関数から順序対の集合へ。 -/
Statement {α β : Type*} (R : α → β → Prop) (a : α) (b : β) : (a, b) ∈ TextII.setOfRelation R ↔ R a b := by
  Hint (strict := true) "左辺は定義上 {R} {a} {b} です。同値を証明できます。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.setOfRelation

Conclusion "
### 紙の証明
関係 R に対応する集合は、第一成分と第二成分が R を満たす順序対を集めたものである。(a,b) の二成分はそれぞれ a と b なので、所属の条件はちょうど R(a,b) となる。
"
