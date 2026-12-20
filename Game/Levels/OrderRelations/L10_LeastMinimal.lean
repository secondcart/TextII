import Game.Topics.OrderRelations

World "OrderRelations"
Level 10
Title "最小元なら極小元"

Introduction "
第9問の順序の向きを逆にします。`TextII.MinimalIn` では、m より真に小さい元 b の条件を `R b m ∧ b ≠ m` と書きます。どちら向きの比較が最小性から得られますか。
"

/-- 最小元なら極小元。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) : TextII.MinimalIn R B m := by
  Hint "所属の証明は既にあります。"
  Hint (hidden := true) "入力例　`refine ⟨{hm}.1, ?_⟩`"
  refine ⟨hm.1, ?_⟩
  Hint "{m} より真に小さい元が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "証人と三条件を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨b, hb, hbm, hne⟩`"
  rcases h with ⟨b, hb, hbm, hne⟩
  Hint (strict := true) "{b} が集合に属するので、{m} の最小性から、今ある比較とは逆向きの関係が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`have hmb : {R} {m} {b} := {hm}.2 {b} {hb}`"
  have hmb : R m b := hm.2 b hb
  Hint "反対称性から {b} = {m} となり矛盾します。"
  Hint (hidden := true) "入力例　`exact {hne} ({hR}.2.1 {b} {m} {hbm} {hmb})`"
  exact hne (hR.2.1 b m hbm hmb)

NewDefinition TextII.MinimalIn
NewTheorem TextII.greatestMaximal

Conclusion "
### 証明を振り返る
最小元の下に別の元があると仮定しても、最小性から両向きの比較が成立して二元は一致します。したがって最小元は極小です。
"
