import Game.Topics.PowersetsProducts

/-! # 第9回の補足教材

ゲーム中と同じ記法、紙の課題、公式の書き換えを通常の Lean で確かめます。
-/

-- 第1問の表示：Set.powerset は 𝒫 A です。
/--
trace: α : Type u_1
A B : Set α
⊢ B ∈ 𝒫 A ↔ B ⊆ A
-/
#guard_msgs in
example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  trace_state
  rfl

-- 第8回第23・24問の fun の表示と代入は定義上同じです。
/--
trace: α : Type u_1
ι : Type u_2
U : Set α
A : ι → Set α
x : α
⊢ (∃ i, x ∈ (fun j => U \ A j) i) ↔ ∃ i, x ∈ U \ A i
-/
#guard_msgs in
example {α ι : Type*} (U : Set α) (A : ι → Set α) (x : α) :
    (∃ i, x ∈ (fun j => U \ A j) i) ↔ ∃ i, x ∈ U \ A i := by
  trace_state
  rfl

-- 第9問の紙の課題：三元集合の部分集合を要素数ごとに列挙します。
example : ({1, 2, 3} : Finset ℕ).powerset =
    ({∅, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}} :
      Finset (Finset ℕ)) := by
  decide

example : ({1, 1, 2, 3} : Finset ℕ).powerset.card = 8 := by
  decide

example : TextII.two.powerset = ({∅, {1}, {2}, {1, 2}} : Finset (Finset ℕ)) := by
  decide

-- 第14問の紙の課題：対角の場合は外側も内側も一点集合です。
example {α : Type*} (a : α) :
    TextII.kuratowski a a = ({{a}} : Set (Set α)) := by
  unfold TextII.kuratowski
  ext S
  simp

-- 第25問の紙の課題：積を二方向に列挙し、共通の元がないことを確認します。
example : TextII.exerciseA ×ˢ TextII.exerciseB =
    ({(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)} : Finset (ℕ × ℕ)) := by
  decide

example : TextII.exerciseB ×ˢ TextII.exerciseA =
    ({(4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3)} : Finset (ℕ × ℕ)) := by
  decide

example : (TextII.exerciseA ×ˢ TextII.exerciseB) ∩
    (TextII.exerciseB ×ˢ TextII.exerciseA) = ∅ := by
  decide

-- 第22・26・28問の公式を再利用する練習は decide 一手では閉じません。
example {α : Type*} (A : Finset α) (hA : A.card = 3) :
    A.powerset.card = 8 := by
  fail_if_success decide
  rw [TextII.powersetCard]
  rw [hA]
  norm_num

-- 第26問は ×ˢ の表示からそのまま公式で書き換えられることも確認します。
/--
trace: α : Type u_1
β : Type u_2
A : Finset α
B : Finset β
hA : A.card = 3
hB : B.card = 2
⊢ (A ×ˢ B).card = 6
-/
#guard_msgs in
example {α β : Type*} (A : Finset α) (B : Finset β)
    (hA : A.card = 3) (hB : B.card = 2) : (A ×ˢ B).card = 6 := by
  fail_if_success decide
  trace_state
  rw [Finset.card_product]
  rw [hA, hB]

example {α β : Type*} (A : Finset α) (B : Finset β)
    (hA : A.card = 3) (hB : B.card = 2) :
    (A.powerset ×ˢ B.powerset).card = 32 := by
  fail_if_success decide
  rw [Finset.card_product]
  rw [TextII.powersetCard, TextII.powersetCard]
  rw [hA, hB]
  norm_num

-- 第29問の紙の課題：一般の特徴付けの逆向きは古典論理を使います。
example {α β : Type*} (A : Set α) (B : Set β) :
    Set.prod A B = (∅ : Set (α × β)) ↔ A = ∅ ∨ B = ∅ := by
  constructor
  · intro h
    by_cases ha : A = ∅
    · exact Or.inl ha
    · right
      by_contra hb
      have hA : A.Nonempty := Set.nonempty_iff_ne_empty.mpr ha
      have hB : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hb
      rcases hA with ⟨a, hma⟩
      rcases hB with ⟨b, hmb⟩
      have hp : (a, b) ∈ Set.prod A B := ⟨hma, hmb⟩
      rw [h] at hp
      exact hp
  · intro h
    ext p
    constructor
    · intro hp
      rcases h with ha | hb
      · have hpa := hp.1
        rw [ha] at hpa
        exact hpa
      · have hpb := hp.2
        rw [hb] at hpb
        exact hpb
    · intro hf
      exact False.elim hf

-- どの公理に依存するかは、ゲーム内で使ったタクティクとは別に調べられます。
-- Mathlib から取り込んだ有限集合の定理は Classical.choice に依存します。
-- この回では、その定理を使った後に排中律による場合分けはしていません。
/-- info: 'TextII.powersetCard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TextII.powersetCard
/-- info: 'Finset.card_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Finset.card_product
/-- info: 'Finset.mem_powerset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Finset.mem_powerset
/-- info: 'Finset.mem_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Finset.mem_product
/-- info: 'TextII.pairEqIff' does not depend on any axioms -/
#guard_msgs in
#print axioms TextII.pairEqIff
