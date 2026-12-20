import Game.Topics.OrderRelations

World "OrderRelations"
Level 7
Title "最大元の一意性"

Introduction "
`R a b` を「a は b 以下」と読みます。B の最大元 m には、`m ∈ B` と「B のすべての元が m 以下」という二つの条件があります。最大元の候補が二つあるとき、どこで所属の条件が効くでしょうか。
"

/-- 最大元の一意性。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) (hn : TextII.GreatestIn R B n) : m = n := by
  Hint (strict := true) "{m} は集合の元なので最大元 {n} 以下です。"
  Hint (hidden := true) (strict := true) "入力例　`have hmn : {R} {m} {n} := {hn}.2 {m} {hm}.1`"
  have hmn : R m n := hn.2 m hm.1
  Hint (strict := true) "今度は {m} の最大性を使います。{n} が集合に属することは、どの仮定の第一成分ですか。"
  Hint (hidden := true) (strict := true) "入力例　`have hnm : {R} {n} {m} := {hm}.2 {n} {hn}.1`"
  have hnm : R n m := hm.2 n hn.1
  Hint "半順序の反対称性から等号を得ます。"
  Hint (hidden := true) "入力例　`exact {hR}.2.1 {m} {n} {hmn} {hnm}`"
  exact hR.2.1 m n hmn hnm

NewDefinition TextII.GreatestIn

Conclusion "
### 紙の証明
二つの最大元 m, n を取ります。m は集合の元なので最大元 n 以下です。逆に n も最大元 m 以下です。反対称性から m = n となるため、最大元が存在すれば一意です。
"
