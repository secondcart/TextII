import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 5
Title "空集合の冪集合は一点集合"

Introduction "空集合の冪集合には空集合そのものが一つだけ含まれます。集合の集合なので外延性は一段だけ使います。"

/-- 空集合の冪集合は一点集合。表示された命題を証明してください。 -/
Statement {α : Type*} : Set.powerset (∅ : Set α) = ({∅} : Set (Set α)) := by
  Hint "`apply Set.ext` で集合の外延性を一段だけ適用します。`ext` が再帰的に作用するのを避けます。"
  apply Set.ext
  Hint "冪集合の元として任意の集合 B を取ります。"
  intro B
  Hint "左の所属は包含、右の所属は空集合との等号です。"
  change B ⊆ (∅ : Set α) ↔ B = ∅
  Hint "同値を両方向に分けます。"
  constructor
  Hint "B が空集合に含まれると仮定します。"
  intro hB
  Hint "空集合は B にも含まれます。双方向の包含から等号を得ます。"
  exact Set.Subset.antisymm hB (Set.empty_subset B)
  Hint "B = ∅ と仮定します。"
  intro hB
  Hint "B を空集合に置き換えます。"
  subst B
  Hint "空集合は空集合の部分集合でもあります。"
  exact Set.empty_subset (∅ : Set α)


Conclusion "空集合は元を持ちませんが、その冪集合は元を一つ持ちます。"
