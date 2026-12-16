import Game.Topics.OrderRelations

World "OrderRelations"
Level 12
Title "一点を除いた集合は真部分集合"

Introduction "真部分集合全体 properSets X を定義します。元 a を一つ除けば真部分集合になります。"

/-- 一点を除いた集合は真部分集合。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : X \ {a} ∈ TextII.properSets X := by
  Hint "真部分集合の定義を展開します。"
  Hint (hidden := true) "入力例：`change (X \\ \\{a}) ⊆ X ∧ (X \\ \\{a}) ≠ X`。変数名は画面に合わせてください。"
  change (X \ {a}) ⊆ X ∧ (X \ {a}) ≠ X
  Hint "包含と非等号を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "差集合の元 x を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "差集合の定義の第一条件が X への所属です。"
  Hint (hidden := true) "入力例：`exact hx.1`。変数名は画面に合わせてください。"
  exact hx.1
  Hint "差集合が X 自身に等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro heq`。変数名は画面に合わせてください。"
  intro heq
  Hint "a の所属を差集合への所属に書き換えます。"
  Hint (hidden := true) "入力例：`rw [← heq] at ha`。変数名は画面に合わせてください。"
  rw [← heq] at ha
  Hint "a が自分の一点集合に属するので矛盾です。"
  Hint (hidden := true) "入力例：`exact ha.2 (Set.mem_singleton_iff.mpr rfl)`。変数名は画面に合わせてください。"
  exact ha.2 (Set.mem_singleton_iff.mpr rfl)

NewDefinition TextII.properSets
NewTheorem TextII.maximalGreatest

Conclusion "a が X に属していたことが非等号の根拠です。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 真部分集合の定義を展開します。 Lean：`change (X \\ {a}) ⊆ X ∧ (X \\ {a}) ≠ X`\n2. 結論を構成する条件を個別に示す。 包含と非等号を分けます。 Lean：`constructor`\n3. 仮定を置くか、任意の対象を固定する。 差集合の元 x を取ります。 Lean：`intro x hx`\n4. 得られた証明を現在の結論に適用する。 差集合の定義の第一条件が X への所属です。 Lean：`exact hx.1`\n5. 仮定を置くか、任意の対象を固定する。 差集合が X 自身に等しいと仮定します。 Lean：`intro heq`\n6. 等式または同値を用いて書き換える。 a の所属を差集合への所属に書き換えます。 Lean：`rw [← heq] at ha`\n7. 得られた証明を現在の結論に適用する。 a が自分の一点集合に属するので矛盾です。 Lean：`exact ha.2 (Set.mem_singleton_iff.mpr rfl)`"
