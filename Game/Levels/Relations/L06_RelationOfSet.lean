import Game.Topics.Relations

World "Relations"
Level 6
Title "順序対の集合から命題関数へ"

Introduction "
今度は順序対の集合 S から出発します。`TextII.relationOfSet S` に a と b をこの順に渡したとき、どの組の所属を調べることになるでしょうか。
"

/-- 順序対の集合から命題関数へ。 -/
Statement {α β : Type*} (S : Set (α × β)) (a : α) (b : β) : TextII.relationOfSet S a b ↔ (a, b) ∈ S := by
  Hint "二つの引数から組を作ると、定義だけでどこまで簡単になりますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.relationOfSet

Conclusion "
### 紙の証明
S に対応する関係は、二つの引数を順に組にして、その組が S に属するかを調べます。a と b を渡すと `(a, b) ∈ S` となるので、両辺は定義から一致します。
"
