import Game.Doc.Quantifiers

namespace TextII

/-- 教科書の自然数（正の自然数）。値と正性の証明を持つ部分型です。 -/
abbrev PosNat := {n : ℕ // 0 < n}

/-- 全称量化の否定：反例が存在する。 -/
theorem notBForall {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∀ x ∈ A, P x)) ↔ (∃ x ∈ A, ¬ P x) := by
  constructor
  intro h
  by_contra hnone
  apply h
  intro x hx
  by_contra hpx
  exact hnone ⟨x, hx, hpx⟩
  intro h hall
  rcases h with ⟨x, hx, hpx⟩
  exact hpx (hall x hx)

/-- 存在量化の否定：どの元も満たさない。 -/
theorem notBExists {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∃ x ∈ A, P x)) ↔ (∀ x ∈ A, ¬ P x) := by
  constructor
  intro h x hx hp
  exact h ⟨x, hx, hp⟩
  intro h hex
  rcases hex with ⟨x, hx, hp⟩
  exact h x hx hp

/-- 型全体での全称量化の否定。 -/
theorem notAll {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  constructor
  intro h
  by_contra hnone
  apply h
  intro x
  by_contra hx
  exact hnone ⟨x, hx⟩
  intro h hall
  rcases h with ⟨x, hx⟩
  exact hx (hall x)

/-- 型全体での存在量化の否定。 -/
theorem notExists {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  constructor
  intro h x hx
  exact h ⟨x, hx⟩
  intro h hex
  rcases hex with ⟨x, hx⟩
  exact h x hx

end TextII

/-- 正の自然数だけを集めた部分型です。 -/
DefinitionDoc TextII.PosNat as "正の自然数（TextII.PosNat）"
/-- 全称量化の否定：反例が存在する。 -/
TheoremDoc TextII.notBForall as "全称量化の否定：反例が存在する（TextII.notBForall）"
/-- 存在量化の否定：どの元も満たさない。 -/
TheoremDoc TextII.notBExists as "存在量化の否定：どの元も満たさない（TextII.notBExists）"
/-- 型全体での全称量化の否定。 -/
TheoremDoc TextII.notAll as "型全体での全称量化の否定（TextII.notAll）"
/-- 型全体での存在量化の否定。 -/
TheoremDoc TextII.notExists as "型全体での存在量化の否定（TextII.notExists）"
