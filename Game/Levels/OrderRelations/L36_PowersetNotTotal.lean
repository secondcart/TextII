import Game.Topics.OrderRelations

World "OrderRelations"
Level 36
Title "演習12.4-C：冪集合は全順序でない"

Introduction "比較不能な二元を具体的に選びます。二つの一点集合を考えます。"

/-- 演習12.4-C：冪集合は全順序でない。表示された命題を証明してください。 -/
Statement : ¬ (∀ S ∈ Set.powerset TextII.X2, ∀ T ∈ Set.powerset TextII.X2, S ⊆ T ∨ T ⊆ S) := by
  Hint "冪集合で任意の二元が比較可能だと仮定します。"
  intro h
  Hint "1 は X2 の元です。"
  have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl
  Hint "2 も X2 の元です。"
  have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl
  Hint "1 の一点集合は X2 に含まれます。"
  have hs : ({1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 h1
  Hint "2 の一点集合も X2 に含まれます。"
  have ht : ({2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 h2
  Hint "比較可能性を二つの一点集合に適用します。"
  rcases h _ hs _ ht with hst | hts
  Hint "第一の場合は 1 が 2 の一点集合に属します。"
  have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp (hst (Set.mem_singleton_iff.mpr rfl))
  Hint "1 と 2 は異なります。"
  omega
  Hint "第二の場合は 2 が 1 の一点集合に属します。"
  have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp (hts (Set.mem_singleton_iff.mpr rfl))
  Hint "こちらも矛盾します。"
  omega

NewDefinition TextII.X2
NewTheorem TextII.singletonSubset

Conclusion "半順序であることと全順序であることは異なります。"
