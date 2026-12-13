import Game.Topics.Sets

namespace TextII

/-- 対称差の講義用定義。 -/
def symDiffLocal {α : Type*} (A B : Set α) : Set α := (A \ B) ∪ (B \ A)

/-- 相対補集合のDe Morgan：和集合の否定。 -/
theorem relativeDeMorganUnion {α : Type*} (U A B : Set α) : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  ext x
  change (x ∈ U ∧ ¬ (x ∈ A ∨ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∧ (x ∈ U ∧ x ∉ B))
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  constructor
  refine ⟨hu, ?_⟩
  intro ha
  exact hn (Or.inl ha)
  refine ⟨hu, ?_⟩
  intro hb
  exact hn (Or.inr hb)
  intro h
  rcases h with ⟨⟨hu, hna⟩, ⟨_, hnb⟩⟩
  refine ⟨hu, ?_⟩
  intro hab
  rcases hab with ha | hb
  exact hna ha
  exact hnb hb

/-- 相対補集合のDe Morgan：共通部分の否定。 -/
theorem relativeDeMorganInter {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  classical
  ext x
  change (x ∈ U ∧ ¬ (x ∈ A ∧ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∨ (x ∈ U ∧ x ∉ B))
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  by_cases ha : x ∈ A
  right
  refine ⟨hu, ?_⟩
  intro hb
  exact hn ⟨ha, hb⟩
  left
  exact ⟨hu, ha⟩
  intro h
  rcases h with ⟨hu, hna⟩ | ⟨hu, hnb⟩
  refine ⟨hu, ?_⟩
  intro hab
  exact hna hab.1
  refine ⟨hu, ?_⟩
  intro hab
  exact hnb hab.2

/-- 分配法則：共通部分が外側。 -/
theorem interDistribUnion {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  change (x ∈ A ∧ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C))
  constructor
  intro h
  rcases h with ⟨ha, hbc⟩
  rcases hbc with hb | hc
  left
  exact ⟨ha, hb⟩
  right
  exact ⟨ha, hc⟩
  intro h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩
  exact ⟨ha, Or.inl hb⟩
  exact ⟨ha, Or.inr hc⟩

/-- 分配法則：和集合が外側。 -/
theorem unionDistribInter {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext x
  change (x ∈ A ∨ (x ∈ B ∧ x ∈ C)) ↔ ((x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∨ x ∈ C))
  constructor
  intro h
  rcases h with ha | ⟨hb, hc⟩
  exact ⟨Or.inl ha, Or.inl ha⟩
  exact ⟨Or.inr hb, Or.inr hc⟩
  intro h
  rcases h with ⟨hab, hac⟩
  rcases hab with ha | hb
  exact Or.inl ha
  rcases hac with ha | hc
  exact Or.inl ha
  exact Or.inr ⟨hb, hc⟩

/-- 対称差が空集合であるための必要十分条件。 -/
theorem symDiffEmptyIff {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
  classical
  constructor
  intro h
  ext x
  constructor
  intro ha
  by_contra hnb
  have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨ha, hnb⟩
  rw [h] at hx
  change False at hx
  exact hx
  intro hb
  by_contra hna
  have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨hb, hna⟩
  rw [h] at hx
  change False at hx
  exact hx
  intro h
  subst B
  ext x
  change ((x ∈ A ∧ x ∉ A) ∨ (x ∈ A ∧ x ∉ A)) ↔ False
  constructor
  intro hx
  rcases hx with ⟨ha, hna⟩ | ⟨ha, hna⟩
  exact hna ha
  exact hna ha
  intro hf
  exact False.elim hf

end TextII

/-- 型 α のすべての元を含む集合。 -/
DefinitionDoc Set.univ as "全体集合（Set.univ）"
/-- 差集合の和として定義した対称差。 -/
DefinitionDoc TextII.symDiffLocal as "対称差（symDiffLocal）"
/-- 相対補集合のDe Morgan：和集合の否定。 -/
TheoremDoc TextII.relativeDeMorganUnion as "relativeDeMorganUnion"
/-- 相対補集合のDe Morgan：共通部分の否定。 -/
TheoremDoc TextII.relativeDeMorganInter as "relativeDeMorganInter"
/-- 分配法則：共通部分が外側。 -/
TheoremDoc TextII.interDistribUnion as "interDistribUnion"
/-- 分配法則：和集合が外側。 -/
TheoremDoc TextII.unionDistribInter as "unionDistribInter"
/-- 対称差が空集合であるための必要十分条件。 -/
TheoremDoc TextII.symDiffEmptyIff as "symDiffEmptyIff"
