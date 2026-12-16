import Game.Topics.OrderRelations

World "OrderRelations"
Level 9
Title "最大元なら極大元"

Introduction "
最大元は集合の全要素以上の元、極大元は自分より真に上の元がない元です。比較できない二元があると違いが生じます。

極大元は自分より真に大きい元がない元です。最大元の条件より弱い条件です。
"

/-- 最大元なら極大元。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) : TextII.MaximalIn R B m := by
  Hint (strict := true) "最大元の所属を極大元の所属に使います。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hm}.1, ?_⟩`"
  refine ⟨hm.1, ?_⟩
  Hint (strict := true) "{m} より真に大きい元があると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "元 b と所属・順序・非等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨b, hb, hmb, hne⟩`"
  rcases h with ⟨b, hb, hmb, hne⟩
  Hint (strict := true) "最大元の定義から {b} は {m} 以下です。"
  Hint (hidden := true) (strict := true) "入力例　`have hbm : {R} {b} {m} := {hm}.2 {b} {hb}`"
  have hbm : R b m := hm.2 b hb
  Hint (strict := true) "反対称性による等号が非等号と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hne} ({hR}.2.1 {m} {b} {hmb} {hbm})`"
  exact hne (hR.2.1 m b hmb hbm)

NewDefinition TextII.MaximalIn
NewTheorem TextII.leastUnique

Conclusion "
### 証明を振り返る
最大元より上にある集合の元を取ると、最大性から逆向きの不等式も成り立ちます。反対称性によりその元は最大元自身です。
"
