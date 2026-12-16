import Game.Topics.OrderRelations

World "OrderRelations"
Level 7
Title "最大元の一意性"

Introduction "
最大元は集合の全要素以上の元、極大元は自分より真に上の元がない元です。比較できない二元があると違いが生じます。

最大元は集合に属する必要があります。二つ存在したとして反対称性を使います。
"

/-- 最大元の一意性。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) (hn : TextII.GreatestIn R B n) : m = n := by
  Hint (strict := true) "{m} は集合の元なので最大元 {n} 以下です。"
  Hint (hidden := true) (strict := true) "入力例　`have hmn : {R} {m} {n} := {hn}.2 {m} {hm}.1`"
  have hmn : R m n := hn.2 m hm.1
  Hint (strict := true) "同様に {n} は {m} 以下です。途中で使う `{R} {n} {m}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hnm : {R} {n} {m} := {hm}.2 {n} {hn}.1`"
  have hnm : R n m := hm.2 n hn.1
  Hint (strict := true) "半順序の反対称性から等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hR}.2.1 {m} {n} {hmn} {hnm}`"
  exact hR.2.1 m n hmn hnm

NewDefinition TextII.GreatestIn

Conclusion "
### 紙の証明
二つの最大元 m, n を取ります。m は集合の元なので最大元 n 以下です。逆に n も最大元 m 以下です。反対称性から m = n となるため、最大元が存在すれば一意です。
"
