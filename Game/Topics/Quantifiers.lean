import Game.Doc.Quantifiers

namespace TextII

/-- 正の自然数。自然数の値と、それが正である証明を持つ部分型です。 -/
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

/-- 全体集合についての全称量化の否定を、型全体に読み替えます。 -/
theorem notAll {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  have h := TextII.notBForall Set.univ P
  rw [Set.forall_mem_univ] at h
  rw [Set.exists_mem_univ] at h
  exact h

/-- 型全体での存在量化の否定を、全体集合の場合に帰着させます。 -/
theorem notExists {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  rw [← Set.exists_mem_univ]
  rw [← Set.forall_mem_univ]
  exact TextII.notBExists Set.univ P

end TextII

/-- `TextII.PosNat = {n : ℕ // 0 < n}`

`TextII.PosNat` は正の自然数の型です。`n : TextII.PosNat` は自然数の値と、正である証明の組です。
値を取り出す `n.val` は、画面では `↑n` と表示されます。例えば `↑m ≤ ↑n` は `m.val ≤ n.val` と入力できます。 -/
DefinitionDoc TextII.PosNat as "正の自然数（TextII.PosNat）"

/-- `TextII.notBForall A P : ¬ (∀ x ∈ A, P x) ↔ ∃ x ∈ A, ¬ P x`
「すべての元が満たす」の否定は、集合 `A` の中に反例があることです。
`rw [TextII.notBForall]` で、全称の否定を反例の存在に書き換えます。 -/
TheoremDoc TextII.notBForall as "集合内の全称の否定（TextII.notBForall）"

/-- `TextII.notBExists A P : ¬ (∃ x ∈ A, P x) ↔ ∀ x ∈ A, ¬ P x`
条件を満たす元が集合 `A` に存在しないとき、`A` のどの元でも条件が成り立ちません。
`simp only [TextII.notBExists]` で、量化記号の内側にある存在の否定も書き換えられます。 -/
TheoremDoc TextII.notBExists as "集合内の存在の否定（TextII.notBExists）"

/-- `TextII.notAll P : ¬ (∀ x, P x) ↔ ∃ x, ¬ P x`
`rw [TextII.notAll]` で、型全体についての全称の否定を反例の存在に書き換えます。
`h : ¬ (∀ x, P x)` があれば `(TextII.notAll P).mp h` で `∃ x, ¬ P x` を得ます。 -/
TheoremDoc TextII.notAll as "型全体の全称の否定（TextII.notAll）"

/-- `TextII.notExists P : ¬ (∃ x, P x) ↔ ∀ x, ¬ P x`
`rw [TextII.notExists]` で、存在の否定を「どの元でも条件が成り立たない」に書き換えます。
`h : ¬ (∃ x, P x)` があれば `(TextII.notExists P).mp h a` で特定の元 `a` について `¬ P a` を得ます。 -/
TheoremDoc TextII.notExists as "型全体の存在の否定（TextII.notExists）"
