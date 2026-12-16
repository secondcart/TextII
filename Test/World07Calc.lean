import Game.Topics.SetOperations

/-! ゲーム外の補助教材。和集合を引く等式を、所属条件の同値変形から calc で示す。 -/
example {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  ext x
  calc
    x ∈ A \ (B ∪ C) ↔ x ∈ A ∧ ¬ (x ∈ B ∨ x ∈ C) := by rfl
    _ ↔ x ∈ A ∧ (x ∉ B ∧ x ∉ C) := by
      rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]
    _ ↔ (x ∈ A ∧ x ∉ B) ∧ (x ∈ A ∧ x ∉ C) := by
      constructor
      · intro h
        rcases h with ⟨ha, hnb, hnc⟩
        exact ⟨⟨ha, hnb⟩, ⟨ha, hnc⟩⟩
      · intro h
        rcases h with ⟨⟨ha, hnb⟩, ⟨_, hnc⟩⟩
        exact ⟨ha, hnb, hnc⟩
    _ ↔ x ∈ (A \ B) ∩ (A \ C) := by rfl

-- 講座に沿った古典論理による第二分配法則の別解。
example {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  classical
  ext x
  change (x ∈ A ∨ (x ∈ B ∧ x ∈ C)) ↔ ((x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∨ x ∈ C))
  constructor
  · intro h
    rcases h with ha | ⟨hb, hc⟩
    · exact ⟨Or.inl ha, Or.inl ha⟩
    · exact ⟨Or.inr hb, Or.inr hc⟩
  · intro h
    rcases h with ⟨hab, hac⟩
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · right
      constructor
      · rcases hab with ha' | hb
        · exact False.elim (ha ha')
        · exact hb
      · rcases hac with ha' | hc
        · exact False.elim (ha ha')
        · exact hc
