import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 2
Title "空集合は冪集合の元"

Introduction "
空集合はどんな集合の部分集合でもあります。第1問の所属と包含の対応を使い、第6回で得た空集合の包含の定理を思い出しましょう。
"

/-- 空集合は冪集合の元。 -/
Statement {α : Type*} (A : Set α) : (∅ : Set α) ∈ Set.powerset A := by
  Hint "空集合はどの集合にも含まれるという結果を、冪集合の所属条件に使います。"
  Hint (hidden := true) "入力例　`exact Set.empty_subset {A}`"
  exact Set.empty_subset A

Conclusion "
### 証明を振り返る
空集合には A の外に出る元が一つもありません。したがって空集合はどの A の部分集合でもあり、冪集合は常に空でない集合です。
"
