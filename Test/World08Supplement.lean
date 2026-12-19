import Game.Topics.SetFamilies

/-! 第7・8回の表示、紙の課題、別解、論理的な公理への依存を通常の Lean で確認する補助教材。 -/

-- 第7回：括弧を補った式と画面で省略された式は同じです。
open Set

example {α : Type*} (U A B : Set α) :
    U \ A ∩ (U \ B) = (U \ A) ∩ (U \ B) := by
  rfl

example {α : Type*} (U A B C : Set α) :
    U \ A ∪ U \ B ∩ (U \ C) = (U \ A) ∪ ((U \ B) ∩ (U \ C)) := by
  rfl

/--
trace: α : Type u_1
U A B C : Set α
⊢ U \ (A ∩ (B ∪ C)) = U \ A ∪ U \ B ∩ (U \ C)
---
trace: α : Type u_1
U A B C : Set α
⊢ U \ A ∪ U \ (B ∪ C) = U \ A ∪ U \ B ∩ (U \ C)
-/
#guard_msgs (whitespace := lax) in
example {α : Type*} (U A B C : Set α) :
    U \ (A ∩ (B ∪ C)) = (U \ A) ∪ ((U \ B) ∩ (U \ C)) := by
  trace_state
  rw [TextII.relativeDeMorganInter U A (B ∪ C)]
  trace_state
  rw [TextII.relativeDeMorganUnion U B C]

-- 第15・16・18問：部分型と実数への型変換が重なると ↑↑n と表示されます。
/--
trace: n : TextII.PositiveIndex
⊢ 0 < ↑↑n
-/
#guard_msgs (whitespace := lax) in
example (n : TextII.PositiveIndex) : 0 < (n.val : ℝ) := by
  trace_state
  exact TextII.indexCastPos n

set_option linter.unusedVariables false in
/--
trace: r : ℝ
n : TextII.PositiveIndex
hn : 1 / r < ↑↑n
hnpos : 0 < ↑↑n
⊢ 0 < ↑↑n
-/
#guard_msgs (whitespace := lax) in
example (r : ℝ) (n : TextII.PositiveIndex) (hn : 1 / r < (n.val : ℝ)) :
    0 < (n.val : ℝ) := by
  have hnpos := TextII.indexCastPos n
  trace_state
  exact hnpos

-- 第11問：添字が空の場合。証人はなく、全称条件は常に成立します。
example {α ι : Type*} [IsEmpty ι] (A : ι → Set α) :
    (⋃ i, A i) = ∅ ∧ (⋂ i, A i) = Set.univ := by
  constructor
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · intro h
      rcases h with ⟨i, hi⟩
      exact IsEmpty.false i
    · intro h
      exact False.elim h
  · ext x
    rw [Set.mem_iInter]
    constructor
    · intro h
      exact True.intro
    · intro h i
      exact False.elim (IsEmpty.false i)

example {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) :
    TextII.relUnion U A = ∅ ∧ TextII.relInter U A = U := by
  constructor
  · ext x
    constructor
    · intro h
      rcases h with ⟨hu, i, hi⟩
      exact IsEmpty.false i
    · intro h
      exact False.elim h
  · ext x
    constructor
    · intro h
      exact h.1
    · intro hu
      exact ⟨hu, fun i => False.elim (IsEmpty.false i)⟩

-- 第20問の紙の課題：右端を含めても共通部分は空です。
example : (⋂ n : TextII.PositiveIndex, Set.Ioc (0 : ℝ) (TextII.radius n)) = ∅ := by
  ext x
  rw [Set.mem_iInter]
  constructor
  · intro hall
    have h1 := hall ⟨1, Nat.zero_lt_succ 0⟩
    have hxpos : 0 < x := h1.1
    rcases TextII.existsRadiusLt x hxpos with ⟨n, hn⟩
    have hx := hall n
    exact (not_le_of_gt hn) hx.2
  · intro hf
    exact False.elim hf

-- 第23問：fun で添字から集合への関数を作ります。
example : (fun t : ℝ => ({t} : Set ℝ)) = TextII.singletonFamily := by
  rfl

example {α ι : Type*} (U : Set α) (A : ι → Set α) (i : ι) :
    (fun j => U \ A j) i = U \ A i := by
  rfl

-- 第26問の紙の課題：和の証人と、共通部分への所属を破る添字。
example (x : ℝ) : ∃ n : TextII.PositiveIndex, x ∈ TextII.closedFamily n := by
  rcases TextII.existsPositiveIndexGt |x| with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  change -(n.val : ℝ) ≤ x ∧ x ≤ (n.val : ℝ)
  have hb := abs_lt.mp hn
  exact ⟨le_of_lt hb.1, le_of_lt hb.2⟩

example (x : ℝ) : ∃ n : TextII.PositiveIndex, x ∉ TextII.rayFamily n := by
  rcases TextII.existsPositiveIndexGt x with ⟨n, hn⟩
  exact ⟨n, not_le_of_gt hn⟩

-- 第21〜24問の純粋な集合論の補題について公理を比較します。
-- 実数の区間の問題では、既知の実数論の補題を前提としています。
/-- info: 'TextII.complIUnion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TextII.complIUnion
/-- info: 'TextII.complIInter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TextII.complIInter
/-- info: 'TextII.relativeComplUnion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TextII.relativeComplUnion
/-- info: 'TextII.relativeComplInter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TextII.relativeComplInter
