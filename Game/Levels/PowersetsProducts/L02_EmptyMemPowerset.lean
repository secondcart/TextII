import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 2
Title "空集合は冪集合の元"

Introduction "空集合はどんな集合の部分集合でもあります。冪集合の定義からこの事実を使います。"

/-- 空集合は冪集合の元。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) : (∅ : Set α) ∈ Set.powerset A := by
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change` で冪集合への所属を包含に変換します。"
  change (∅ : Set α) ⊆ A
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "第6ワールドの定理 `Set.empty_subset A` を使います。"
  exact Set.empty_subset A

Conclusion "空集合は A が空であっても冪集合の元です。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 Lean：`change (∅ : Set α) ⊆ A`\n2. 得られた証明を現在の結論に適用する。 Lean：`exact Set.empty_subset A`"
