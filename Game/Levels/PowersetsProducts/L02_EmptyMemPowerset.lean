import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 2
Title "空集合は冪集合の元"

Introduction "
空集合はどんな集合の部分集合でもあります。冪集合の定義からこの事実を使います。

ここで示すのは `∅ ∈ 𝒫 A` です。
"

/-- 空集合は冪集合の元。 -/
Statement {α : Type*} (A : Set α) : (∅ : Set α) ∈ Set.powerset A := by
  Hint (strict := true) "空集合はどの集合にも含まれるという結果を、冪集合の所属条件に使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.empty_subset {A}`"
  exact Set.empty_subset A

Conclusion "
### 証明を振り返る
空集合には A の外に出る元が一つもありません。したがって空集合はどの A の部分集合でもあり、冪集合は常に空でない集合です。
"
