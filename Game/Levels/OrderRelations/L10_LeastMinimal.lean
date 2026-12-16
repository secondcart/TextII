import Game.Topics.OrderRelations

World "OrderRelations"
Level 10
Title "最小元なら極小元"

Introduction "
最大元は集合の全要素以上の元、極大元は自分より真に上の元がない元です。比較できない二元があると違いが生じます。

最大元と極大元の関係の双対です。
"

/-- 最小元なら極小元。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) : TextII.MinimalIn R B m := by
  Hint (strict := true) "所属の証明は既にあります。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hm}.1, ?_⟩`"
  refine ⟨hm.1, ?_⟩
  Hint (strict := true) "{m} より真に小さい元が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "証人と三条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨b, hb, hbm, hne⟩`"
  rcases h with ⟨b, hb, hbm, hne⟩
  Hint (strict := true) "最小元なので {m} は {b} 以下です。途中で使う `{R} {m} {b}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hmb : {R} {m} {b} := {hm}.2 {b} {hb}`"
  have hmb : R m b := hm.2 b hb
  Hint (strict := true) "反対称性から {b} = {m} となり矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hne} ({hR}.2.1 {b} {m} {hbm} {hmb})`"
  exact hne (hR.2.1 b m hbm hmb)

NewDefinition TextII.MinimalIn
NewTheorem TextII.greatestMaximal

Conclusion "
### 証明を振り返る
最小元の下に別の元があると仮定しても、最小性から両向きの比較が成立して二元は一致します。したがって最小元は極小です。
"
