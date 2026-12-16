import Game.Topics.OrderRelations

World "OrderRelations"
Level 25
Title "一点集合二つの上界の条件"

Introduction "
本文177ページの例を Set ℕ 全体で考えます。台集合は 1,2,3 の冪集合なので、そこでの上界はさらにその部分集合に制限されます。
"

/-- 一点集合二つの上界の条件。 -/
Statement (U : Set ℕ) : TextII.Upper (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U) := by
  Hint (strict := true) "同値を二方向に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{U} が上界だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "一つ目の一点集合が {U} に含まれます。途中で使う `\{1} ⊆ {U}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : (\{1} : Set ℕ) ⊆ {U} := {h} \{1} (Or.inl rfl)`"
  have h1 : ({1} : Set ℕ) ⊆ U := h {1} (Or.inl rfl)
  Hint (strict := true) "二つ目の一点集合も含まれます。途中で使う `\{2} ⊆ {U}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : (\{2} : Set ℕ) ⊆ {U} := {h} \{2} (Or.inr rfl)`"
  have h2 : ({2} : Set ℕ) ⊆ U := h {2} (Or.inr rfl)
  Hint (strict := true) "1 と 2 の所属を個別に示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `1 ∈ {U}` です。1 の所属を示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h1} (Set.mem_singleton_iff.mpr rfl)`"
  exact h1 (Set.mem_singleton_iff.mpr rfl)
  Hint (strict := true) "目標は `2 ∈ {U}` です。2 の所属を示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h2} (Set.mem_singleton_iff.mpr rfl)`"
  exact h2 (Set.mem_singleton_iff.mpr rfl)
  Hint (strict := true) "二つの所属を仮定し、任意のブロックの元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro h S hS x hx`"
  intro h S hS x hx
  Hint (strict := true) "二つの候補に場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hS} with heq | heq`"
  rcases hS with heq | heq
  Hint (strict := true) "一つ目の一点集合に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {S}`"
  subst S
  Hint (strict := true) "その元は 1 に等しいです。途中で使う `{x} = 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {x} = 1 := Set.mem_singleton_iff.mp {hx}`"
  have he : x = 1 := Set.mem_singleton_iff.mp hx
  Hint (strict := true) "{x} を 1 に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "目標は `1 ∈ {U}` です。仮定から所属を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.1`"
  exact h.1
  Hint (strict := true) "二つ目の一点集合に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {S}`"
  subst S
  Hint (strict := true) "その元は 2 に等しいです。途中で使う `{x} = 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {x} = 2 := Set.mem_singleton_iff.mp {hx}`"
  have he : x = 2 := Set.mem_singleton_iff.mp hx
  Hint (strict := true) "{x} を 2 に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "目標は `2 ∈ {U}` です。仮定から所属を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.2`"
  exact h.2

NewDefinition TextII.singletons12

Conclusion "
### 証明を振り返る
包含順序の上界 U は {1} と {2} の両方を含む集合です。これは 1 と 2 がともに U に属するという条件と同じです。
"
