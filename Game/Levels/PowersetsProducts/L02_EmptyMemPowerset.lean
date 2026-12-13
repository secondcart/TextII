import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 2
Title "空集合は冪集合の元"

Introduction "空集合はどんな集合の部分集合でもあります。冪集合の定義からこの事実を使います。"

/-- 空集合は冪集合の元。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) : (∅ : Set α) ∈ Set.powerset A := by
  Hint "`change` で冪集合への所属を包含に変換します。"
  change (∅ : Set α) ⊆ A
  Hint "第6ワールドの定理 `Set.empty_subset A` を使います。"
  exact Set.empty_subset A

Conclusion "空集合は A が空であっても冪集合の元です。"
