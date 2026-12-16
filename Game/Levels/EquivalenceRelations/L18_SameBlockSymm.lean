import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 18
Title "分割から作る関係：対称性"

Introduction "
共通のブロックを一つ取ってみましょう。a と b を入れ替えるとき、ブロック自体を選び直す必要があるか考えます。
"

/-- 分割から作る関係：対称性。 -/
Statement {α : Type*} (P : Set (Set α)) : TextII.RelSymm (TextII.sameBlock P) := by
  Hint (strict := true) "a と b が同じブロックに属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "共通のブロックと二つの所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hab} with ⟨S, hS, ha, hb⟩`"
  rcases hab with ⟨S, hS, ha, hb⟩
  Hint (strict := true) "同じブロックで所属の順序を逆にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{S}, {hS}, {hb}, {ha}⟩`"
  exact ⟨S, hS, hb, ha⟩

Conclusion "
### 紙の証明
a と b が同じブロック S に入るなら、b と a も S に入ります。二つの所属を提示する順を入れ替えるだけです。この議論は任意の集合族で成り立ちます。
"
