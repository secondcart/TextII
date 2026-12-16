import Game.Topics.SetOperations

World "SetOperations"
Level 15
Title "分配法則：共通部分が外側"

Introduction "
分配法則の第一式。連言が選言に分配されることを集合に適用します。

任意の元を一つ選び、左右の集合への所属が同じ条件になるかを調べましょう。
"

/-- 分配法則：共通部分が外側。 -/
Statement {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  Hint (strict := true) "二集合の等式を、任意の元の所属条件の同値に直します。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "共通部分を「かつ」、和集合を「または」と読んで論理式に直します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Set.mem_inter_iff, Set.mem_union]`"
  simp only [Set.mem_inter_iff, Set.mem_union]
  Hint (strict := true) "A への所属を二つの候補に配る向きと、共通の条件として取り出す向きに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず左側に入ると仮定します。最も外側は共通部分です。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "A への所属と、B か C に入るという条件を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨ha, hbc⟩`"
  rcases h with ⟨ha, hbc⟩
  Hint (strict := true) "B に入る場合と C に入る場合で、右辺で選ぶ集合が変わります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hbc} with hb | hc`"
  rcases hbc with hb | hc
  Hint (strict := true) "B に入る枝では、A と B の共通部分を選べます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "A に属する証明と、場合分けで得た {hb} を組にして、選んだ共通部分に入れましょう。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{ha}, {hb}⟩`"
  exact ⟨ha, hb⟩
  Hint (strict := true) "C に入る枝では、A と C の共通部分を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  -- 第8手と共通のヒント（変数名はゴールに合わせて表示）
  exact ⟨ha, hc⟩
  Hint (strict := true) "今度は、和集合になっている右辺から出発します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "どちらの共通部分に属するかで分け、それぞれ二つの所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨ha, hb⟩ | ⟨ha, hc⟩`"
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩
  Hint (strict := true) "最初の枝では A に属し、B の側から内側の和集合に入れます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{ha}, Or.inl {hb}⟩`"
  exact ⟨ha, Or.inl hb⟩
  Hint (strict := true) "次の枝では A への所属は変わらず、C から内側の和集合に入れます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{ha}, Or.inr {hc}⟩`"
  exact ⟨ha, Or.inr hc⟩

Conclusion "
### 紙の証明
x が A に属し、さらに B または C に属するとします。B の場合には A と B の共通部分、C の場合には A と C の共通部分に属します。逆はどちらの場合も A への所属を取り出せます。
"
