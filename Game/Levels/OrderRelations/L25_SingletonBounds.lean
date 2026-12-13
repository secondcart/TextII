import Game.Topics.OrderRelations

World "OrderRelations"
Level 25
Title "一点集合二つの上界の条件"

Introduction "本文177ページの例を Set ℕ 全体で考えます。教科書の台集合は 1,2,3 の冪集合なので、そこでの上界はさらにその部分集合に制限されます。"

/-- 一点集合二つの上界の条件。表示された命題を証明してください。 -/
Statement (U : Set ℕ) : TextII.Upper (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U) := by
  Hint "同値を二方向に分けます。"
  constructor
  Hint "U が上界だと仮定します。"
  intro h
  Hint "一つ目の一点集合が U に含まれます。"
  have h1 : ({1} : Set ℕ) ⊆ U := h {1} (Or.inl rfl)
  Hint "二つ目の一点集合も含まれます。"
  have h2 : ({2} : Set ℕ) ⊆ U := h {2} (Or.inr rfl)
  Hint "1 と 2 の所属を個別に示します。"
  constructor
  Hint "1 の所属を示します。"
  exact h1 (Set.mem_singleton_iff.mpr rfl)
  Hint "2 の所属を示します。"
  exact h2 (Set.mem_singleton_iff.mpr rfl)
  Hint "二つの所属を仮定し、任意のブロックの元を取ります。"
  intro h S hS x hx
  Hint "ブロックは二つの一点集合のどちらかです。"
  change S = ({1} : Set ℕ) ∨ S = {2} at hS
  Hint "二つの候補に場合分けします。"
  rcases hS with heq | heq
  Hint "一つ目の一点集合に置き換えます。"
  subst S
  Hint "その元は 1 に等しいです。"
  have he : x = 1 := Set.mem_singleton_iff.mp hx
  Hint "x を 1 に置き換えます。"
  subst x
  Hint "仮定から所属を得ます。"
  exact h.1
  Hint "二つ目の一点集合に置き換えます。"
  subst S
  Hint "その元は 2 に等しいです。"
  have he : x = 2 := Set.mem_singleton_iff.mp hx
  Hint "x を 2 に置き換えます。"
  subst x
  Hint "仮定から所属を得ます。"
  exact h.2

NewDefinition TextII.singletons12

Conclusion "上界は 1 と 2 を含む集合です。"
