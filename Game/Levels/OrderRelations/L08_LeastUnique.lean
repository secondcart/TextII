import Game.Topics.OrderRelations

World "OrderRelations"
Level 8
Title "最小元の一意性"

Introduction "
最小元は B に属し、B のすべての元以下です。第7問の証明を振り返り、`R m n` を得るために m と n のどちらの最小性を使うか考えましょう。
"

/-- 最小元の一意性。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) (hn : TextII.LeastIn R B n) : m = n := by
  Hint (strict := true) "{m} の最小性を {n} に適用します。{n} が集合に属する証明を添えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hmn : {R} {m} {n} := {hm}.2 {n} {hn}.1`"
  have hmn : R m n := hm.2 n hn.1
  Hint (strict := true) "{n} の最小性に {m} の所属を渡して、比較の向きを逆にしましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hnm : {R} {n} {m} := {hn}.2 {m} {hm}.1`"
  have hnm : R n m := hn.2 m hm.1
  Hint "双方向の関係から等号を得ます。"
  Hint (hidden := true) "入力例　`exact {hR}.2.1 {m} {n} {hmn} {hnm}`"
  exact hR.2.1 m n hmn hnm

NewDefinition TextII.LeastIn
NewTheorem TextII.greatestUnique

Conclusion "
### 紙の証明
最小元 m はすべての元以下なので n 以下です。最小元 n についても同様に n は m 以下です。半順序の反対称性を使うと m と n は一致します。
"
