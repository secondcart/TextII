import Game.Topics.OrderRelations

World "OrderRelations"
Level 34
Title "演習12.4-B：冪集合の最小元"

Introduction "空集合は冪集合の元で、すべての元以下にあります。"

/-- 演習12.4-B：冪集合の最小元。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) : TextII.LeastIn (fun S T : Set α => S ⊆ T) (Set.powerset X) ∅ := by
  Hint "所属と最小性を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "空集合は X の部分集合です。"
  Hint (hidden := true) "入力例：`exact Set.empty_subset X`。変数名は画面に合わせてください。"
  exact Set.empty_subset X
  Hint "冪集合の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro S hS`。変数名は画面に合わせてください。"
  intro S hS
  Hint "空集合はすべての集合に含まれます。"
  Hint (hidden := true) "入力例：`exact Set.empty_subset S`。変数名は画面に合わせてください。"
  exact Set.empty_subset S

NewTheorem TextII.powersetGreatest

Conclusion "冪集合の最小元は空集合です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 所属と最小性を分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 空集合は X の部分集合です。 Lean：`exact Set.empty_subset X`\n3. 仮定を置くか、任意の対象を固定する。 冪集合の任意の元を取ります。 Lean：`intro S hS`\n4. 得られた証明を現在の結論に適用する。 空集合はすべての集合に含まれます。 Lean：`exact Set.empty_subset S`"
