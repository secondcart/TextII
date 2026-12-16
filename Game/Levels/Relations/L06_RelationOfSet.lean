import Game.Topics.Relations

World "Relations"
Level 6
Title "順序対の集合から命題関数へ"

Introduction "
relationOfSet S は二つの成分を受け取り、組が S に属するという命題を返します。
"

/-- 順序対の集合から命題関数へ。 -/
Statement {α β : Type*} (S : Set (α × β)) (a : α) (b : β) : TextII.relationOfSet S a b ↔ (a, b) ∈ S := by
  Hint (strict := true) "relationOfSet の定義より両辺は同じ命題です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.relationOfSet

Conclusion "
### 紙の証明
順序対の集合 S に対応する関係は、二つの入力を順に組にして S に入るかを調べるものと定めた。入力が a と b なら調べるのは (a,b) の所属だから、両辺は同じ命題である。
"
