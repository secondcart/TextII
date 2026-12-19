import Game.Topics.SetOperations

/-! 第7回の補助教材。calc を使った第12問・第19問の別解、
第20問の定理の組み合わせ、紙の課題と公理の依存を通常の Lean で確認する。 -/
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

-- 比較のための分配法則（外側が和集合）の古典論理による別解。
-- ゲームの第16問と異なり、この別解は by_cases で排中律を使います。
example {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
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

-- 第19問の別解。連言の括弧と選言の否定を calc で追います。
example {α : Type*} (A B C : Set α) : (A \ B) \ C = A \ (B ∪ C) := by
  ext x
  calc
    x ∈ (A \ B) \ C ↔ (x ∈ A ∧ x ∉ B) ∧ x ∉ C := by rfl
    _ ↔ x ∈ A ∧ (x ∉ B ∧ x ∉ C) := by exact and_assoc
    _ ↔ x ∈ A ∧ ¬ (x ∈ B ∨ x ∈ C) := by
      rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]
    _ ↔ x ∈ A \ (B ∪ C) := by rfl

-- 第20問。二つの集合版の等式を連ねる別解。
example {α : Type*} (U A B C : Set α) :
    U \ (A ∩ (B ∪ C)) = (U \ A) ∪ ((U \ B) ∩ (U \ C)) := by
  calc
    U \ (A ∩ (B ∪ C)) = (U \ A) ∪ (U \ (B ∪ C)) :=
      TextII.relativeDeMorganInter U A (B ∪ C)
    _ = (U \ A) ∪ ((U \ B) ∩ (U \ C)) := by
      rw [TextII.relativeDeMorganUnion U B C]

-- 第11問の紙の課題。0 は型全体の補集合に入るが、相対補集合には入らない。
example :
    (0 : ℕ) ∈ ({1} : Set ℕ)ᶜ ∧
    (0 : ℕ) ∉ (({1, 2, 3} : Set ℕ) \ {1}) := by
  constructor <;> simp

example : (({1, 2, 3} : Set ℕ) \ {1}) = {2, 3} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

-- 第18問の紙の課題。二つの表示で同じ集合が得られます。
example : TextII.symDiffLocal ({1, 2} : Set ℕ) {2, 3} = {1, 3} := by
  ext x
  unfold TextII.symDiffLocal
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

example : (({1, 2} : Set ℕ) ∪ {2, 3}) \ (({1, 2} : Set ℕ) ∩ {2, 3}) = {1, 3} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

-- 第13問の紙の課題と第12・15・16・18問との比較。
#print axioms TextII.relativeDeMorganUnion
#print axioms TextII.relativeDeMorganInter
#print axioms TextII.interDistribUnion
#print axioms TextII.unionDistribInter
#print axioms TextII.symDiffEmptyIff
