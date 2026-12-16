import Game.Topics.SetOperations

World "SetOperations"
Level 19
Title "和集合を引く差集合"

Introduction "
まず紙で所属条件を展開しましょう。第12問と同じ構造ですが、今回は論理版De Morganの法則を明示的に使い、同値変形を一段ずつ追います。
"

/-- 和集合を引く差集合。 -/
Statement {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  Hint (strict := true) "任意の元を取って、B と C をまとめて除く条件を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "差集合への所属を連言に、和集合への所属を選言に直します。右辺の共通部分も開きます。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]`"
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  Hint (strict := true) "B と C の和集合に入らないという条件を、両方への非所属に分ける法則を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.deMorganOr ({x} ∈ {B}) ({x} ∈ {C})]`"
  rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]
  Hint (strict := true) "残る違いは A への所属が一度か二度かです。両方向に組み替えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左の条件が成り立つと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "A への所属と、B、C それぞれへの非所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨ha, hnb, hnc⟩`"
  rcases h with ⟨ha, hnb, hnc⟩
  Hint (strict := true) "A への所属を二度使い、それぞれ別の非所属と組にしましょう。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨⟨{ha}, {hnb}⟩, ⟨{ha}, {hnc}⟩⟩`"
  exact ⟨⟨ha, hnb⟩, ⟨ha, hnc⟩⟩
  Hint (strict := true) "今度は右の二つの差集合にともに属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "A に入る証明は重複しているので、一つだけ残して二つの非所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨⟨ha, hnb⟩, ⟨_, hnc⟩⟩`"
  rcases h with ⟨⟨ha, hnb⟩, ⟨_, hnc⟩⟩
  Hint (strict := true) "A に入ることを一度だけ使い、その後ろに二つの非所属を並べます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{ha}, {hnb}, {hnc}⟩`"
  exact ⟨ha, hnb, hnc⟩

NewTheorem TextII.symDiffEmptyIff TextII.interDistribUnion TextII.unionDistribInter TextII.relativeDeMorganInter

Conclusion "
### 紙の証明
x が左辺に入るとは、A に属し、B または C に属することがないという意味です。De Morgan の法則により、これは A に属し B にも C にも属さないことです。この条件を二つに分けると右辺への所属と一致します。
"
