import Game.Topics.OrderRelations

World "OrderRelations"
Level 8
Title "最小元の一意性"

Introduction "
最大元は集合の全要素以上の元、極大元は自分より真に上の元がない元です。比較できない二元があると違いが生じます。

最大元の証明の向きを反対にします。
"

/-- 最小元の一意性。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) (hn : TextII.LeastIn R B n) : m = n := by
  Hint (strict := true) "最小元 {m} は集合の元 {n} 以下です。途中で使う `{R} {m} {n}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hmn : {R} {m} {n} := {hm}.2 {n} {hn}.1`"
  have hmn : R m n := hm.2 n hn.1
  Hint (strict := true) "最小元 {n} は {m} 以下です。途中で使う `{R} {n} {m}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hnm : {R} {n} {m} := {hn}.2 {m} {hm}.1`"
  have hnm : R n m := hn.2 m hm.1
  Hint (strict := true) "双方向の関係から等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hR}.2.1 {m} {n} {hmn} {hnm}`"
  exact hR.2.1 m n hmn hnm

NewDefinition TextII.LeastIn
NewTheorem TextII.greatestUnique

Conclusion "
### 紙の証明
最小元 m はすべての元以下なので n 以下です。最小元 n についても同様に n は m 以下です。半順序の反対称性を使うと m と n は一致します。
"
