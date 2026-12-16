import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 5
Title "空集合の冪集合は一点集合"

Introduction "空集合の冪集合には空集合そのものが一つだけ含まれます。集合の集合なので外延性は一段だけ使います。"

/-- 空集合の冪集合は一点集合。表示された命題を証明してください。 -/
Statement {α : Type*} : Set.powerset (∅ : Set α) = ({∅} : Set (Set α)) := by
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply Set.ext` で集合の外延性を一段だけ適用します。`ext` が再帰的に作用するのを避けます。"
  apply Set.ext
  Hint "冪集合の元として任意の集合 B を取ります。"
  Hint (hidden := true) "入力例：`intro B`。変数名は画面に合わせてください。"
  intro B
  Hint "左の所属は包含、右の所属は空集合との等号です。"
  Hint (hidden := true) "入力例：`change B ⊆ (∅ : Set α) ↔ B = ∅`。変数名は画面に合わせてください。"
  change B ⊆ (∅ : Set α) ↔ B = ∅
  Hint "同値を両方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "B が空集合に含まれると仮定します。"
  Hint (hidden := true) "入力例：`intro hB`。変数名は画面に合わせてください。"
  intro hB
  Hint "空集合は B にも含まれます。双方向の包含から等号を得ます。"
  Hint (hidden := true) "入力例：`exact Set.Subset.antisymm hB (Set.empty_subset B)`。変数名は画面に合わせてください。"
  exact Set.Subset.antisymm hB (Set.empty_subset B)
  Hint "B = ∅ と仮定します。"
  Hint (hidden := true) "入力例：`intro hB`。変数名は画面に合わせてください。"
  intro hB
  Hint "B を空集合に置き換えます。"
  Hint (hidden := true) "入力例：`subst B`。変数名は画面に合わせてください。"
  subst B
  Hint "空集合は空集合の部分集合でもあります。"
  Hint (hidden := true) "入力例：`exact Set.empty_subset (∅ : Set α)`。変数名は画面に合わせてください。"
  exact Set.empty_subset (∅ : Set α)


Conclusion "空集合は元を持ちませんが、その冪集合は元を一つ持ちます。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 冪集合の元として任意の集合 B を取ります。 Lean：`intro B`\n3. 定義上等しい具体的な式に読み替える。 左の所属は包含、右の所属は空集合との等号です。 Lean：`change B ⊆ (∅ : Set α) ↔ B = ∅`\n4. 結論を構成する条件を個別に示す。 同値を両方向に分けます。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 B が空集合に含まれると仮定します。 Lean：`intro hB`\n6. 得られた証明を現在の結論に適用する。 空集合は B にも含まれます。双方向の包含から等号を得ます。 Lean：`exact Set.Subset.antisymm hB (Set.empty_subset B)`\n7. 仮定を置くか、任意の対象を固定する。 B = ∅ と仮定します。 Lean：`intro hB`\n8. 等しい対象を置き換える。 B を空集合に置き換えます。 Lean：`subst B`\n9. 得られた証明を現在の結論に適用する。 空集合は空集合の部分集合でもあります。 Lean：`exact Set.empty_subset (∅ : Set α)`"
