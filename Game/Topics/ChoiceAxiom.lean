import Game.Topics.ZFCAxioms
import Mathlib.Order.Zorn
import Mathlib.Order.Preorder.Finite

open Set

namespace TextII
set_option autoImplicit false

def IsChoiceFunction {ι α : Type*} (A : ι → Set α) (c : ι → α) : Prop :=
  ∀ i : ι, c i ∈ A i
def sampleChoiceFamily : Bool → Set ℕ
  | false => {1, 4}
  | true => {2, 3, 5}
def sampleChoiceValue : Bool → ℕ
  | false => 1
  | true => 3
noncomputable def chooseFrom {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ι → α :=
  fun i => Classical.choose (h i)
def intoChoiceUnion {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : ↥(⋃ j, A j) :=
  ⟨c i, Set.mem_iUnion.mpr ⟨i, hc i⟩⟩
def HasLeastMembers {α : Type*} (r : α → α → Prop) : Prop :=
  ∀ S : Set α, S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, r m x
def adjacentFamily (n : ℕ) : Set ℕ := {n, n + 1}
def properThree : Set (Set (Fin 3)) := {S | S ≠ Set.univ}
noncomputable def leastChoice {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ι → α :=
  fun i => Classical.choose (hw (A i) (hA i))
def ProperIdeal {R : Type*} [CommRing R] (S : Set R) : Prop :=
  (0 : R) ∈ S ∧ (∀ a b : R, a ∈ S → b ∈ S → a + b ∈ S) ∧
  (∀ r a : R, a ∈ S → r * a ∈ S) ∧ (1 : R) ∉ S
def properIdeals {R : Type*} [CommRing R] : Set (Set R) := {S | TextII.ProperIdeal S}
def choiceMultiples (k : ℤ) : Set ℤ := {n | k ∣ n}

theorem choiceMem {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ A i := by
  exact hc i

theorem sampleChoiceValid : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue := by
  intro i
  cases i
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]

theorem noChoiceWithEmpty {ι α : Type*} (A : ι → Set α) (i : ι) (h : A i = ∅) : ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  intro he
  rcases he with ⟨c, hc⟩
  have hi : c i ∈ A i := hc i
  rw [h] at hi
  exact hi

theorem emptyFamilyChoice {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  refine ⟨fun i => Empty.elim i, ?_⟩
  intro i
  exact Empty.elim i

theorem chooseFromValid {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.chooseFrom A h) := by
  intro i
  exact Classical.choose_spec (h i)

theorem choiceExists {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.chooseFrom A h, ?_⟩
  exact TextII.chooseFromValid A h

theorem choiceInUnion {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  apply Set.mem_iUnion.mpr
  exact ⟨i, hc i⟩

theorem finiteChoiceZero {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  intro A hA
  refine ⟨Fin.elim0, ?_⟩
  intro i
  exact Fin.elim0 i

theorem choiceConsValid {α : Type*} (n : ℕ) (A : Fin (n + 1) → Set α) (x : α) (c : Fin n → α) (hx : x ∈ A 0) (hc : TextII.IsChoiceFunction (fun i => A i.succ) c) : TextII.IsChoiceFunction A (Fin.cases x c) := by
  intro i
  refine Fin.cases (motive := fun k => Fin.cases x c k ∈ A k) ?_ ?_ i
  rw [Fin.cases_zero]
  exact hx
  intro j
  rw [Fin.cases_succ]
  exact hc j

theorem finiteChoiceStep {α : Type*} (n : ℕ) (ih : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) : ∀ A : Fin (n + 1) → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin (n + 1) → α, TextII.IsChoiceFunction A c := by
  intro A hA
  rcases hA 0 with ⟨x, hx⟩
  rcases ih (fun i => A i.succ) (fun i => hA i.succ) with ⟨c, hc⟩
  refine ⟨Fin.cases x c, ?_⟩
  exact TextII.choiceConsValid n A x c hx hc

theorem finiteChoice {α : Type*} (n : ℕ) : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  exact Nat.rec (motive := fun k => ∀ A : Fin k → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin k → α, TextII.IsChoiceFunction A c) TextII.finiteChoiceZero TextII.finiteChoiceStep n

theorem natHasLeast : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  classical
  intro S hS
  refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩
  intro x hx
  exact Nat.find_min' hS hx

theorem midpointMem (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  change a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b
  constructor
  linarith
  linarith

theorem countableChoice {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  exact TextII.choiceExists A hA

theorem adjacentChoice : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  intro n
  change n ∈ ({n, n + 1} : Set ℕ)
  exact Set.mem_insert_iff.mpr (Or.inl rfl)

theorem adjacentInj : Function.Injective TextII.adjacentFamily := by
  intro n m h
  have hn : n ∈ TextII.adjacentFamily n := TextII.adjacentChoice n
  have hm : m ∈ TextII.adjacentFamily m := TextII.adjacentChoice m
  rw [h] at hn
  rw [← h] at hm
  change n ∈ ({m, m + 1} : Set ℕ) at hn
  change m ∈ ({n, n + 1} : Set ℕ) at hm
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  omega

theorem intNotWellOrdered : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  intro hw
  rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩
  have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))
  omega

theorem positiveHalfMem (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  change 0 < m ∧ m ≤ 1 at hm
  change 0 < m / 2 ∧ m / 2 ≤ 1
  constructor
  linarith [hm.1]
  linarith [hm.2]

theorem positiveIntervalNoLeast : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  intro he
  rcases he with ⟨m, hm, hmin⟩
  have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm
  have hle : m ≤ m / 2 := hmin (m / 2) hhalf
  change 0 < m ∧ m ≤ 1 at hm
  linarith [hm.1]

theorem unitIntervalHalfMem (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property
  change 0 ≤ m.val / 2 ∧ m.val / 2 ≤ 1
  constructor
  linarith [hm]
  linarith [hbound.2]

theorem unitIntervalNotWellOrdered : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  intro hw
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : ({x : TextII.ClosedInterval | 0 < x.val} : Set TextII.ClosedInterval).Nonempty := ⟨⟨1, h1⟩, (show (0 : ℝ) < 1 from by norm_num)⟩
  rcases hw _ hne with ⟨m, hm, hmin⟩
  change 0 < m.val at hm
  have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm
  have hpos : (0 : ℝ) < m.val / 2 := by linarith
  have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos
  linarith

theorem properThreeEmpty : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  change (∅ : Set (Fin 3)) ≠ Set.univ
  intro h
  have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0
  rw [← h] at hx
  exact hx

theorem choiceChainComparable (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (X Y : Set (Fin 3)) (hX : X ∈ C) (hY : Y ∈ C) : X ⊆ Y ∨ Y ⊆ X := by
  exact hC.total hX hY

theorem chainMaximalUpper (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  intro X hX
  rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX
  exact hXM
  exact hM.2 hX hMX

theorem finiteChainMaximal (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  have hfin : C.Finite := Set.toFinite C
  exact Set.Finite.exists_maximal hfin hne

theorem properChainBound (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  classical
  by_cases hne : C.Nonempty
  rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩
  refine ⟨M, hSub hM.1, ?_⟩
  exact TextII.chainMaximalUpper C hChain M hM
  refine ⟨∅, TextII.properThreeEmpty, ?_⟩
  intro X hX
  exact False.elim (hne ⟨X, hX⟩)

theorem properThreeMaximal : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  apply zorn_le₀ TextII.properThree
  exact TextII.properChainBound

theorem leastChoiceSpec {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) (i : ι) : TextII.leastChoice r hw A hA i ∈ A i ∧ ∀ x ∈ A i, r (TextII.leastChoice r hw A hA i) x := by
  exact Classical.choose_spec (hw (A i) (hA i))

theorem leastChoiceValid {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA) := by
  intro i
  exact (TextII.leastChoiceSpec r hw A hA i).1

theorem choiceLeastUnique {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  have hab : r a b := hminA b hb
  have hba : r b a := hminB a ha
  exact hanti a b hab hba

theorem choiceFromLeast {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.leastChoice r hw A hA, ?_⟩
  exact TextII.leastChoiceValid r hw A hA

theorem zeroProperIdeal {R : Type*} [CommRing R] [Nontrivial R] : TextII.ProperIdeal ({0} : Set R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact Set.mem_singleton_iff.mpr rfl
  intro a b ha hb
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  have hb0 : b = 0 := Set.mem_singleton_iff.mp hb
  apply Set.mem_singleton_iff.mpr
  rw [ha0, hb0, add_zero]
  intro r a ha
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  apply Set.mem_singleton_iff.mpr
  rw [ha0, mul_zero]
  intro h1
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

theorem idealUnionZero {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hne : C.Nonempty) : (0 : R) ∈ ⋃₀ C := by
  rcases hne with ⟨J, hJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).1⟩

theorem idealUnionAdd {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (a b : R) (ha : a ∈ ⋃₀ C) (hb : b ∈ ⋃₀ C) : a + b ∈ ⋃₀ C := by
  rcases Set.mem_sUnion.mp ha with ⟨I, hI, haI⟩
  rcases Set.mem_sUnion.mp hb with ⟨J, hJ, hbJ⟩
  rcases hC.total hI hJ with hIJ | hJI
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.1 a b (hIJ haI) hbJ⟩
  exact Set.mem_sUnion.mpr ⟨I, hI, (hP I hI).2.1 a b haI (hJI hbJ)⟩

theorem idealUnionMul {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (r a : R) (ha : a ∈ ⋃₀ C) : r * a ∈ ⋃₀ C := by
  rcases Set.mem_sUnion.mp ha with ⟨J, hJ, haJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.2.1 r a haJ⟩

theorem idealUnionNotOne {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) : (1 : R) ∉ ⋃₀ C := by
  intro h1
  rcases Set.mem_sUnion.mp h1 with ⟨J, hJ, h1J⟩
  exact (hP J hJ).2.2.2 h1J

theorem chainUnionProper {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (hne : C.Nonempty) : TextII.ProperIdeal (⋃₀ C) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact TextII.idealUnionZero C hP hne
  intro a b ha hb
  exact TextII.idealUnionAdd C hP hC a b ha hb
  intro r a ha
  exact TextII.idealUnionMul C hP r a ha
  exact TextII.idealUnionNotOne C hP

theorem idealUnionBound {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  intro a ha
  exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩

theorem nonChainUnionNotIdeal : ¬ TextII.ProperIdeal (TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3) := by
  intro h
  have h2 : (2 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inl ⟨1, by norm_num⟩
  have h3 : (3 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inr ⟨1, by norm_num⟩
  have h5 := h.2.1 2 3 h2 h3
  change (2 : ℤ) ∣ (2 + 3) ∨ (3 : ℤ) ∣ (2 + 3) at h5
  norm_num at h5

theorem idealChainBound {R : Type*} [CommRing R] [Nontrivial R] (C : Set (Set R)) (hSub : C ⊆ TextII.properIdeals) (hC : IsChain (fun I J : Set R => I ≤ J) C) : ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M := by
  classical
  by_cases hne : C.Nonempty
  refine ⟨⋃₀ C, ?_, ?_⟩
  exact TextII.chainUnionProper C (fun J hJ => hSub hJ) hC hne
  intro J hJ
  exact TextII.idealUnionBound C J hJ
  refine ⟨({0} : Set R), TextII.zeroProperIdeal, ?_⟩
  intro J hJ
  exact False.elim (hne ⟨J, hJ⟩)

theorem maximalProperIdeal {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  change ∃ M : Set R, Maximal (fun X => X ∈ (TextII.properIdeals : Set (Set R))) M
  apply zorn_le₀ (TextII.properIdeals : Set (Set R))
  exact TextII.idealChainBound

end TextII

/-- 各添字 i について c i が A i に属するという条件です。 -/
DefinitionDoc TextII.IsChoiceFunction as "TextII.IsChoiceFunction"
/-- 二つの集合を添字 false と true に割り当てます。 -/
DefinitionDoc TextII.sampleChoiceFamily as "TextII.sampleChoiceFamily"
/-- 各集合から一つの元を明示的に選ぶ写像です。 -/
DefinitionDoc TextII.sampleChoiceValue as "TextII.sampleChoiceValue"
/-- 存在命題から Classical.choose で証人を選ぶ非計算的な写像です。 -/
DefinitionDoc TextII.chooseFrom as "TextII.chooseFrom"
/-- 選択関数の終域を集合族の和集合に狭めます。 -/
DefinitionDoc TextII.intoChoiceUnion as "TextII.intoChoiceUnion"
/-- 非空部分集合すべてに最小元が存在する条件です。全順序の条件は別途必要です。 -/
DefinitionDoc TextII.HasLeastMembers as "TextII.HasLeastMembers"
/-- 自然数 n と n+1 からなる集合族です。 -/
DefinitionDoc TextII.adjacentFamily as "TextII.adjacentFamily"
/-- 三元集合 Fin 3 の真部分集合全体です。 -/
DefinitionDoc TextII.properThree as "TextII.properThree"
/-- 最小元の存在を使って選択関数を作ります。Lean の選択原理を利用します。 -/
DefinitionDoc TextII.leastChoice as "TextII.leastChoice"
/-- 可換環の真のイデアルの条件。0、加法、環の元による乗法、1の非所属を表します。 -/
DefinitionDoc TextII.ProperIdeal as "TextII.ProperIdeal"
/-- 真のイデアル全体を集めた集合です。 -/
DefinitionDoc TextII.properIdeals as "TextII.properIdeals"
/-- 整数 k の倍数全体です。 -/
DefinitionDoc TextII.choiceMultiples as "TextII.choiceMultiples"
/-- 選択関数の条件。 -/
TheoremDoc TextII.choiceMem as "TextII.choiceMem"
/-- 有限集合族から具体的に選ぶ。 -/
TheoremDoc TextII.sampleChoiceValid as "TextII.sampleChoiceValid"
/-- 空集合を含む族には選択関数がない。 -/
TheoremDoc TextII.noChoiceWithEmpty as "TextII.noChoiceWithEmpty"
/-- 空の添字集合なら選択関数は存在する。 -/
TheoremDoc TextII.emptyFamilyChoice as "TextII.emptyFamilyChoice"
/-- 一般の選択：選んだ元が条件を満たす。 -/
TheoremDoc TextII.chooseFromValid as "TextII.chooseFromValid"
/-- 一般の選択関数の存在。 -/
TheoremDoc TextII.choiceExists as "TextII.choiceExists"
/-- 選んだ元は集合族の和集合に属する。 -/
TheoremDoc TextII.choiceInUnion as "TextII.choiceInUnion"
/-- 有限選択：帰納法の基底段階。 -/
TheoremDoc TextII.finiteChoiceZero as "TextII.finiteChoiceZero"
/-- 有限選択：先頭と残りを組み合わせる。 -/
TheoremDoc TextII.choiceConsValid as "TextII.choiceConsValid"
/-- 有限選択：帰納段階。 -/
TheoremDoc TextII.finiteChoiceStep as "TextII.finiteChoiceStep"
/-- 有限個の選択関数の存在：数学的帰納法。 -/
TheoremDoc TextII.finiteChoice as "TextII.finiteChoice"
/-- 自然数の非空部分集合には最小元がある。 -/
TheoremDoc TextII.natHasLeast as "TextII.natHasLeast"
/-- 明示的な選択：閉区間の中点。 -/
TheoremDoc TextII.midpointMem as "TextII.midpointMem"
/-- 一般の選択を可算族に特殊化する。 -/
TheoremDoc TextII.countableChoice as "TextII.countableChoice"
/-- 演習24.3(1)-A：隣接する自然数から小さい方を選ぶ。 -/
TheoremDoc TextII.adjacentChoice as "TextII.adjacentChoice"
/-- 演習24.3(1)-B：集合から添字が一意に決まる。 -/
TheoremDoc TextII.adjacentInj as "TextII.adjacentInj"
/-- 演習24.3(2)-A：整数の通常の順序は整列順序でない。 -/
TheoremDoc TextII.intNotWellOrdered as "TextII.intNotWellOrdered"
/-- 最小元の候補を半分にする。 -/
TheoremDoc TextII.positiveHalfMem as "TextII.positiveHalfMem"
/-- 演習24.3(2)-B：半開区間には最小元がない。 -/
TheoremDoc TextII.positiveIntervalNoLeast as "TextII.positiveIntervalNoLeast"
/-- 閉区間の中で正の元を半分にする。 -/
TheoremDoc TextII.unitIntervalHalfMem as "TextII.unitIntervalHalfMem"
/-- 演習24.3(2)-C：閉区間の通常の順序は整列順序でない。 -/
TheoremDoc TextII.unitIntervalNotWellOrdered as "TextII.unitIntervalNotWellOrdered"
/-- 三元集合の真部分集合に空集合が含まれる。 -/
TheoremDoc TextII.properThreeEmpty as "TextII.properThreeEmpty"
/-- 鎖の二つの元は比較可能。 -/
TheoremDoc TextII.choiceChainComparable as "TextII.choiceChainComparable"
/-- 鎖の極大元は鎖の上界になる。 -/
TheoremDoc TextII.chainMaximalUpper as "TextII.chainMaximalUpper"
/-- 有限非空の鎖は極大元を持つ。 -/
TheoremDoc TextII.finiteChainMaximal as "TextII.finiteChainMaximal"
/-- 演習24.3(3)：全ての鎖が上界を持つ。 -/
TheoremDoc TextII.properChainBound as "TextII.properChainBound"
/-- Zornの補題：三元集合の真部分集合の極大元。 -/
TheoremDoc TextII.properThreeMaximal as "TextII.properThreeMaximal"
/-- 整列順序の最小元による選択：証人の性質。 -/
TheoremDoc TextII.leastChoiceSpec as "TextII.leastChoiceSpec"
/-- 演習24.3(4)-A：最小元を選ぶと選択関数になる。 -/
TheoremDoc TextII.leastChoiceValid as "TextII.leastChoiceValid"
/-- 演習24.3(4)-B：反対称性から最小元は一意。 -/
TheoremDoc TextII.choiceLeastUnique as "TextII.choiceLeastUnique"
/-- 演習24.3(4)-C：最小元の存在条件から選択関数の存在。 -/
TheoremDoc TextII.choiceFromLeast as "TextII.choiceFromLeast"
/-- 発展：零イデアルは真のイデアル。 -/
TheoremDoc TextII.zeroProperIdeal as "TextII.zeroProperIdeal"
/-- 鎖の合併：0を含む。 -/
TheoremDoc TextII.idealUnionZero as "TextII.idealUnionZero"
/-- 鎖の合併：加法の閉性。 -/
TheoremDoc TextII.idealUnionAdd as "TextII.idealUnionAdd"
/-- 鎖の合併：環の元による乗法の閉性。 -/
TheoremDoc TextII.idealUnionMul as "TextII.idealUnionMul"
/-- 鎖の合併：1を含まない。 -/
TheoremDoc TextII.idealUnionNotOne as "TextII.idealUnionNotOne"
/-- 非空の鎖の合併は真のイデアル。 -/
TheoremDoc TextII.chainUnionProper as "TextII.chainUnionProper"
/-- 合併は族の各元を含む。 -/
TheoremDoc TextII.idealUnionBound as "TextII.idealUnionBound"
/-- 反例：2の倍数と3の倍数の和集合はイデアルでない。 -/
TheoremDoc TextII.nonChainUnionNotIdeal as "TextII.nonChainUnionNotIdeal"
/-- 任意の真のイデアルの鎖は上界を持つ。 -/
TheoremDoc TextII.idealChainBound as "TextII.idealChainBound"
/-- 命題24.4：Zornの補題による極大イデアルの存在。 -/
TheoremDoc TextII.maximalProperIdeal as "TextII.maximalProperIdeal"
/-- 鎖を表す条件。異なる二元の比較可能性を要求します。 -/
DefinitionDoc IsChain as "IsChain"
/-- 指定された述語を満たし、それより真に大きい同じ述語の元がないことを表します。 -/
DefinitionDoc Maximal as "Maximal"
/-- 反射的な関係では鎖の任意の二元が比較可能です。 -/
TheoremDoc IsChain.total as "IsChain.total"
/-- 有限非空集合に極大元が存在します。 -/
TheoremDoc Set.Finite.exists_maximal as "Set.Finite.exists_maximal"
/-- 集合内のすべての鎖が集合内の上界を持つならば極大元が存在します。空の鎖も含みます。 -/
TheoremDoc zorn_le₀ as "zorn_le₀"
/-- 集合族の合併への所属は、ある族の元への所属と同値です。 -/
TheoremDoc Set.mem_sUnion as "Set.mem_sUnion"
