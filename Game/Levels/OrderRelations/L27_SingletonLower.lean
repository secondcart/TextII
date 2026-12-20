import Game.Topics.OrderRelations

World "OrderRelations"
Level 27
Title "二つの一点集合の下界"

Introduction "
第25問と同じ `Set ℕ` 全体から、今度は下界 L を探します。`Or.inl rfl` と `Or.inr rfl` で二つの一点集合の所属を示し、どちらにも含まれる L に元があり得るかを考えましょう。
"

/-- 二つの一点集合の下界。 -/
Statement (L : Set ℕ) : TextII.Lower (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 L ↔ L = ∅ := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{L} が下界だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "下界は一つ目の一点集合に含まれます。上界のときと包含の向きがどう違いますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : {L} ⊆ (\{1} : Set ℕ) := {h} \{1} (Or.inl rfl)`"
  have h1 : L ⊆ ({1} : Set ℕ) := h {1} (Or.inl rfl)
  Hint (strict := true) "二つ目の一点集合にも同じ下界の条件を適用し、{L} が満たすもう一方の包含を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : {L} ⊆ (\{2} : Set ℕ) := {h} \{2} (Or.inr rfl)`"
  have h2 : L ⊆ ({2} : Set ℕ) := h {2} (Or.inr rfl)
  Hint "双方向の包含から等号を示します。"
  Hint (hidden := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint "{L} の元 x を仮定します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "第一の包含から {x} = 1 を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have he1 : {x} = 1 := Set.mem_singleton_iff.mp ({h1} {hx})`"
  have he1 : x = 1 := Set.mem_singleton_iff.mp (h1 hx)
  Hint (strict := true) "第二の包含から {x} = 2 を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have he2 : {x} = 2 := Set.mem_singleton_iff.mp ({h2} {hx})`"
  have he2 : x = 2 := Set.mem_singleton_iff.mp (h2 hx)
  Hint "矛盾を示します。"
  Hint (hidden := true) "入力例　`exfalso`"
  exfalso
  Hint "自然数 1 と 2 は異なります。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "空集合はどの集合にも含まれます。"
  Hint (hidden := true) "入力例　`exact Set.empty_subset {L}`"
  exact Set.empty_subset L
  Hint "{L} = 空集合を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "{L} を空集合に置き換えます。"
  Hint (hidden := true) "入力例　`subst {L}`"
  subst L
  Hint "この集合族の任意の元 S を取ります。"
  Hint (hidden := true) "入力例　`intro S hS`"
  intro S hS
  Hint "空集合は任意の集合に含まれます。"
  Hint (hidden := true) "入力例　`exact Set.empty_subset {S}`"
  exact Set.empty_subset S

NewTheorem TextII.singletonSup

Conclusion "
### 証明を振り返る
下界 L に元があれば、それは同時に 1 と 2 に等しくなります。よって L は空で、実際に空集合は両方の部分集合です。
"
