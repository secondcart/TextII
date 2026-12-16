import Game.Topics.Relations

World "Relations"
Level 6
Title "順序対の集合から命題関数へ"

Introduction "relationOfSet S は二つの成分を受け取り、組が S に属するという命題を返します。"

/-- 順序対の集合から命題関数へ。表示された命題を証明してください。 -/
Statement {α β : Type*} (S : Set (α × β)) (a : α) (b : β) : TextII.relationOfSet S a b ↔ (a, b) ∈ S := by
  Hint "relationOfSet の定義より両辺は同じ命題です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.relationOfSet

Conclusion "集合と命題関数は同じ関係を表現できます。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 relationOfSet の定義より両辺は同じ命題です。 Lean：`rfl`"
