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
  refine ⟨Empty.elim, ?_⟩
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
  revert n
  apply TextII.natInduction
  exact TextII.finiteChoiceZero
  exact TextII.finiteChoiceStep

theorem natHasLeast : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  classical
  intro S hS
  refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩
  intro x hx
  exact Nat.find_min' hS hx

theorem midpointMem (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  constructor
  linarith
  linarith

theorem countableChoice {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  exact TextII.choiceExists A hA

theorem adjacentChoice : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  intro n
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
  constructor
  linarith [hm.1]
  linarith [hm.2]

theorem positiveIntervalNoLeast : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  intro he
  rcases he with ⟨m, hm, hmin⟩
  have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm
  have hle : m ≤ m / 2 := hmin (m / 2) hhalf
  linarith [hm.1]

theorem unitIntervalHalfMem (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property
  constructor
  linarith [hm]
  linarith [hbound.2]

theorem unitIntervalNotWellOrdered : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  intro hw
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : {x : TextII.ClosedInterval | 0 < x.val}.Nonempty := ⟨⟨1, h1⟩, by norm_num⟩
  rcases hw _ hne with ⟨m, hm, hmin⟩
  change 0 < m.val at hm
  have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm
  have hpos : (0 : ℝ) < m.val / 2 := by linarith
  have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos
  linarith

theorem properThreeEmpty : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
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
  by_cases hne : C.Nonempty
  refine ⟨⋃₀ C, ?_, ?_⟩
  exact TextII.chainUnionProper C hSub hC hne
  intro J hJ
  exact TextII.idealUnionBound C J hJ
  refine ⟨({0} : Set R), TextII.zeroProperIdeal, ?_⟩
  intro J hJ
  exact False.elim (hne ⟨J, hJ⟩)

theorem maximalProperIdeal {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  apply zorn_le₀ (TextII.properIdeals : Set (Set R))
  exact TextII.idealChainBound

end TextII

/--
`TextII.IsChoiceFunction A c = (∀ i, c i ∈ A i)`

`A : ι → Set α` は集合族、`c : ι → α` は選び方です。`hc` がこの条件の証明なら、`hc i` で指定した添字の所属だけを取り出せます。
-/
DefinitionDoc TextII.IsChoiceFunction as "TextII.IsChoiceFunction"

/--
`TextII.sampleChoiceFamily i = (if i then {2, 3, 5} else {1, 4})`

`false` と `true` が二つの箱の名前です。`cases i` で枝を分けると、それぞれの箱の中身を計算できます。
-/
DefinitionDoc TextII.sampleChoiceFamily as "TextII.sampleChoiceFamily"

/--
`TextII.sampleChoiceValue i = (if i then 3 else 1)`

添字 `i` に対して選ぶ自然数を指定した関数です。`TextII.sampleChoiceFamily i` と同じ添字で比べて、選んだ数が候補に入るかを調べます。
-/
DefinitionDoc TextII.sampleChoiceValue as "TextII.sampleChoiceValue"

/--
`TextII.chooseFrom A h i = Classical.choose (h i)`

`h i : (A i).Nonempty` から一つ選ぶ非計算的な定義です。`Classical.choose_spec (h i)` が、選んだ値の所属を保証します。
-/
DefinitionDoc TextII.chooseFrom as "TextII.chooseFrom"

/--
`TextII.intoChoiceUnion A c hc i = ⟨c i, Set.mem_iUnion.mpr ⟨i, hc i⟩⟩`

値の型は `↥(⋃ j, A j)` です。`.val` で元の値 `c i` を、`.property` で和集合への所属証明を取り出せます。
-/
DefinitionDoc TextII.intoChoiceUnion as "TextII.intoChoiceUnion"

/--
`TextII.HasLeastMembers r = (∀ S : Set α, S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, r m x)`

`hw S hS` は、空でない `S` の各元 `x` に対して `r m x` を満たす `m ∈ S` を与えます。ここでは最小元の存在だけを要求します。整列順序と呼ぶには `r` が全順序であることも必要です。
-/
DefinitionDoc TextII.HasLeastMembers as "TextII.HasLeastMembers"

/--
`TextII.adjacentFamily n = {n, n + 1}`

`Set.mem_insert_iff` と `Set.mem_singleton_iff` で、所属を隣り合う二つの自然数のどちらかに等しいという条件に直せます。
-/
DefinitionDoc TextII.adjacentFamily as "TextII.adjacentFamily"

/--
`TextII.properThree = {S : Set (Fin 3) | S ≠ Set.univ}`

`Fin 3` の三つの元を全部は含まない集合の族です。`S ∈ TextII.properThree` を示すには、`S = Set.univ` と仮定して、欠けている元を調べられます。
-/
DefinitionDoc TextII.properThree as "TextII.properThree"

/--
`TextII.leastChoice r hw A hA i = Classical.choose (hw (A i) (hA i))`

`hw : TextII.HasLeastMembers r` と `hA i : (A i).Nonempty` を使います。`TextII.leastChoiceSpec` で所属と最小性を一緒に取り出せます。
-/
DefinitionDoc TextII.leastChoice as "TextII.leastChoice"

/--
`TextII.ProperIdeal I = (0 ∈ I ∧ (∀ a b, a ∈ I → b ∈ I → a + b ∈ I) ∧ (∀ r a, a ∈ I → r * a ∈ I) ∧ 1 ∉ I)`

`[CommRing R]` のもとで `h.1` は零の所属、`h.2.1` は加法、`h.2.2.1` は環の元による乗法、`h.2.2.2` は単位元が入らないことを表します。
-/
DefinitionDoc TextII.ProperIdeal as "TextII.ProperIdeal"

/--
`TextII.properIdeals = {I : Set R | TextII.ProperIdeal I}`

可換環 `R` の真のイデアル全体です。`C ⊆ TextII.properIdeals` は `C` の各元が四つの条件を満たすという仮定に使えます。
-/
DefinitionDoc TextII.properIdeals as "TextII.properIdeals"

/--
`TextII.choiceMultiples k = {n : ℤ | k ∣ n}`

`a ∈ TextII.choiceMultiples k` は `k ∣ a` と読めます。和集合への所属を調べるときは、二つの整除条件を選言でつなぎます。
-/
DefinitionDoc TextII.choiceMultiples as "TextII.choiceMultiples"

/--
`TextII.choiceMem A c : TextII.IsChoiceFunction A c → ∀ i, c i ∈ A i`

`TextII.choiceMem A c hc i` は `hc i` と同じ所属を示します。族と選択関数には同じ添字を渡します。
-/
TheoremDoc TextII.choiceMem as "TextII.choiceMem"

/--
`TextII.sampleChoiceValid : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue`

`TextII.sampleChoiceValid false` と `TextII.sampleChoiceValid true` で、具体的な選び方が満たす二つの所属条件を得られます。
-/
TheoremDoc TextII.sampleChoiceValid as "TextII.sampleChoiceValid"

/--
`TextII.noChoiceWithEmpty A i : A i = ∅ → ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c`

`TextII.noChoiceWithEmpty A i h` には、一つの添字での等式 `h : A i = ∅` があれば十分です。
-/
TheoremDoc TextII.noChoiceWithEmpty as "TextII.noChoiceWithEmpty"

/--
`TextII.emptyFamilyChoice A : ∃ c : Empty → α, TextII.IsChoiceFunction A c`

添字を与えることができないので、`Empty.elim` で関数を作れます。終域が空でも通用します。
-/
TheoremDoc TextII.emptyFamilyChoice as "TextII.emptyFamilyChoice"

/--
`TextII.chooseFromValid A h : TextII.IsChoiceFunction A (TextII.chooseFrom A h)`

`h : ∀ i, (A i).Nonempty` を渡します。`TextII.chooseFromValid A h i` で、指定した添字における選択の正しさが得られます。
-/
TheoremDoc TextII.chooseFromValid as "TextII.chooseFromValid"

/--
`TextII.choiceExists A : (∀ i, (A i).Nonempty) → ∃ c : ι → α, TextII.IsChoiceFunction A c`

`rcases TextII.choiceExists A h with ⟨c, hc⟩` で関数とその性質を分けられます。この存在証明は `Classical.choose` を使います。
-/
TheoremDoc TextII.choiceExists as "TextII.choiceExists"

/--
`TextII.choiceInUnion A c : TextII.IsChoiceFunction A c → ∀ i, c i ∈ ⋃ j, A j`

`TextII.choiceInUnion A c hc i` は、和集合への所属の証人に添字 `i` 自身を使います。
-/
TheoremDoc TextII.choiceInUnion as "TextII.choiceInUnion"

/--
`TextII.finiteChoiceZero (α := α) : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c`

有限選択の帰納法で集合が 0 個のときに使います。`Fin.elim0` から空の関数が得られます。
-/
TheoremDoc TextII.finiteChoiceZero as "TextII.finiteChoiceZero"

/--
`TextII.choiceConsValid n A x c : x ∈ A 0 → TextII.IsChoiceFunction (fun i => A i.succ) c → TextII.IsChoiceFunction A (Fin.cases x c)`

`TextII.choiceConsValid n A x c hx hc` に先頭の所属と残りの選択条件を渡します。`Fin.cases x c` は 0 で `x`、`i.succ` で `c i` を返します。
-/
TheoremDoc TextII.choiceConsValid as "TextII.choiceConsValid"

/--
`TextII.finiteChoiceStep (α := α) n : (∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) → ∀ B : Fin (n + 1) → Set α, (∀ i, (B i).Nonempty) → ∃ d : Fin (n + 1) → α, TextII.IsChoiceFunction B d`

帰納法の仮定 `ih` を `TextII.finiteChoiceStep n ih` に渡すと、任意の `n + 1` 個の族に使える形になります。
-/
TheoremDoc TextII.finiteChoiceStep as "TextII.finiteChoiceStep"

/--
`TextII.finiteChoice (α := α) n : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c`

`TextII.finiteChoice n A hA` は非空集合が有限個のときの選択です。関数の存在を個数についての帰納法で示します。
-/
TheoremDoc TextII.finiteChoice as "TextII.finiteChoice"

/--
`TextII.natHasLeast : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b)`

`TextII.natHasLeast S hS` は空でない自然数の集合に最小元を与えます。証明では `Nat.find` に必要な所属の判定に古典論理を使います。
-/
TheoremDoc TextII.natHasLeast as "TextII.natHasLeast"

/--
`TextII.midpointMem a b : a ≤ b → (a + b) / 2 ∈ Set.Icc a b`

`TextII.midpointMem a b h` は中点が閉区間に入ることを示します。`a = b` の場合も使えます。
-/
TheoremDoc TextII.midpointMem as "TextII.midpointMem"

/--
`TextII.countableChoice A : (∀ n, (A n).Nonempty) → ∃ c : ℕ → α, TextII.IsChoiceFunction A c`

`TextII.countableChoice A hA` で自然数全体にわたる関数を一度に得ます。一般の `TextII.choiceExists` を自然数添字に特殊化しています。
-/
TheoremDoc TextII.countableChoice as "TextII.countableChoice"

/--
`TextII.adjacentChoice : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n)`

`TextII.adjacentChoice n` は `n ∈ TextII.adjacentFamily n` を与えます。添字をそのまま返す規則です。
-/
TheoremDoc TextII.adjacentChoice as "TextII.adjacentChoice"

/--
`TextII.adjacentInj : Function.Injective TextII.adjacentFamily`

`TextII.adjacentInj h` は、二つの候補集合の等号 `h` から添字の等号を導きます。
-/
TheoremDoc TextII.adjacentInj as "TextII.adjacentInj"

/--
`TextII.intNotWellOrdered : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b)`

整数全体には最小元がありません。`TextII.intNotWellOrdered hw` は、通常の順序に最小元の存在条件 `hw` を仮定したときの矛盾です。
-/
TheoremDoc TextII.intNotWellOrdered as "TextII.intNotWellOrdered"

/--
`TextII.positiveHalfMem m : m ∈ Set.Ioc (0 : ℝ) 1 → m / 2 ∈ Set.Ioc (0 : ℝ) 1`

`TextII.positiveHalfMem m hm` が与える二つの不等式のうち、`.1` は正であること、`.2` は上端以下であることです。
-/
TheoremDoc TextII.positiveHalfMem as "TextII.positiveHalfMem"

/--
`TextII.positiveIntervalNoLeast : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x`

`TextII.positiveIntervalNoLeast ⟨m, hm, hmin⟩` で、半開区間の元に最小性を仮定したときの矛盾を得ます。
-/
TheoremDoc TextII.positiveIntervalNoLeast as "TextII.positiveIntervalNoLeast"

/--
`TextII.unitIntervalHalfMem m : 0 < m.val → m.val / 2 ∈ Set.Icc (0 : ℝ) 1`

`⟨m.val / 2, TextII.unitIntervalHalfMem m hm⟩` は `TextII.ClosedInterval` の元です。正であることは別に示します。
-/
TheoremDoc TextII.unitIntervalHalfMem as "TextII.unitIntervalHalfMem"

/--
`TextII.unitIntervalNotWellOrdered : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val)`

`TextII.unitIntervalNotWellOrdered` は、閉区間の正の元だけを集めた部分集合を使います。閉区間全体の最小元は 0 です。
-/
TheoremDoc TextII.unitIntervalNotWellOrdered as "TextII.unitIntervalNotWellOrdered"

/--
`TextII.properThreeEmpty : (∅ : Set (Fin 3)) ∈ TextII.properThree`

`TextII.properThreeEmpty` は、真部分集合を一つ指定したいときに使えます。空の鎖に対する上界にもなります。
-/
TheoremDoc TextII.properThreeEmpty as "TextII.properThreeEmpty"

/--
`TextII.choiceChainComparable C : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C → ∀ X Y : Set (Fin 3), X ∈ C → Y ∈ C → X ⊆ Y ∨ Y ⊆ X`

`TextII.choiceChainComparable C hC X Y hX hY` は包含の向きを選言で返します。`X = Y` の場合も含めて使えます。
-/
TheoremDoc TextII.choiceChainComparable as "TextII.choiceChainComparable"

/--
`TextII.chainMaximalUpper C : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C → ∀ M : Set (Fin 3), Maximal (fun X => X ∈ C) M → ∀ X ∈ C, X ⊆ M`

`TextII.chainMaximalUpper C hC M hM X hX` は `X ⊆ M` を与えます。鎖の中では極大元とすべての元が比較できます。
-/
TheoremDoc TextII.chainMaximalUpper as "TextII.chainMaximalUpper"

/--
`TextII.finiteChainMaximal C : C.Nonempty → ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M`

`TextII.finiteChainMaximal C hne` に鎖の仮定は要りません。`Fin 3` の部分集合からなる族は有限なので、非空性だけで極大元が得られます。
-/
TheoremDoc TextII.finiteChainMaximal as "TextII.finiteChainMaximal"

/--
`TextII.properChainBound C : C ⊆ TextII.properThree → IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C → ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M`

`TextII.properChainBound` を `zorn_le₀` に渡せます。上界は真部分集合の族に属すればよく、鎖自体が空のときも扱います。
-/
TheoremDoc TextII.properChainBound as "TextII.properChainBound"

/--
`TextII.properThreeMaximal : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M`

`⟨M, hM⟩` と分けると `hM.1` は真部分集合であること、`hM.2` は真部分集合のまま厳密には広げられないことを示します。
-/
TheoremDoc TextII.properThreeMaximal as "TextII.properThreeMaximal"

/--
`TextII.leastChoiceSpec r hw A hA i : TextII.leastChoice r hw A hA i ∈ A i ∧ ∀ x ∈ A i, r (TextII.leastChoice r hw A hA i) x`

`hw : TextII.HasLeastMembers r` と `hA : ∀ i, (A i).Nonempty` を渡すと、`.1` で所属、`.2` で最小性が得られます。
-/
TheoremDoc TextII.leastChoiceSpec as "TextII.leastChoiceSpec"

/--
`TextII.leastChoiceValid r hw A hA : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA)`

`hw : TextII.HasLeastMembers r` と各集合の非空性 `hA` のもとで、`TextII.leastChoiceValid r hw A hA i` は選んだ元が `A i` に入ることを示します。
-/
TheoremDoc TextII.leastChoiceValid as "TextII.leastChoiceValid"

/--
`TextII.choiceLeastUnique r : TextII.RelAntisymm r → ∀ (S : Set α) (a b : α), a ∈ S → b ∈ S → (∀ x ∈ S, r a x) → (∀ x ∈ S, r b x) → a = b`

`TextII.choiceLeastUnique r hanti S a b ha hb hminA hminB` で二つの最小元の一致を示せます。二方向の比較を等号にするのが反対称性 `hanti` です。
-/
TheoremDoc TextII.choiceLeastUnique as "TextII.choiceLeastUnique"

/--
`TextII.choiceFromLeast r : TextII.HasLeastMembers r → ∀ A : ι → Set α, (∀ i, (A i).Nonempty) → ∃ c : ι → α, TextII.IsChoiceFunction A c`

`TextII.choiceFromLeast r hw A hA` は最小元の存在を使います。反対称性の仮定がないため、`Classical.choose` で候補の一つを取ります。
-/
TheoremDoc TextII.choiceFromLeast as "TextII.choiceFromLeast"

/--
`TextII.zeroProperIdeal (R := R) : TextII.ProperIdeal ({0} : Set R)`

`[CommRing R]` と `[Nontrivial R]` のもとで使えます。`one_ne_zero` によって単位元が零イデアルに入らないことが分かります。
-/
TheoremDoc TextII.zeroProperIdeal as "TextII.zeroProperIdeal"

/--
`TextII.idealUnionZero C : (∀ I ∈ C, TextII.ProperIdeal I) → C.Nonempty → (0 : R) ∈ ⋃₀ C`

可換環 `R` で族から一つ `J` を取り出すために非空性を使います。`TextII.idealUnionZero C hP hne` に鎖の仮定は不要です。
-/
TheoremDoc TextII.idealUnionZero as "TextII.idealUnionZero"

/--
`TextII.idealUnionAdd C : (∀ I ∈ C, TextII.ProperIdeal I) → IsChain (fun I J : Set R => I ≤ J) C → ∀ a b : R, a ∈ ⋃₀ C → b ∈ ⋃₀ C → a + b ∈ ⋃₀ C`

`TextII.idealUnionAdd C hP hC a b ha hb` は、`hC.total` で両方の元が入るイデアルを見つけ、そこで加法の閉性を使います。
-/
TheoremDoc TextII.idealUnionAdd as "TextII.idealUnionAdd"

/--
`TextII.idealUnionMul C : (∀ I ∈ C, TextII.ProperIdeal I) → ∀ r a : R, a ∈ ⋃₀ C → r * a ∈ ⋃₀ C`

`TextII.idealUnionMul C hP r a ha` には `a` の所属先が一つ分かれば十分です。`r` は可換環の任意の元です。
-/
TheoremDoc TextII.idealUnionMul as "TextII.idealUnionMul"

/--
`TextII.idealUnionNotOne C : (∀ I ∈ C, TextII.ProperIdeal I) → (1 : R) ∉ ⋃₀ C`

`TextII.idealUnionNotOne C hP` に単位元の所属を渡すと矛盾を得ます。どのイデアルにも `1` が入らないことを使います。
-/
TheoremDoc TextII.idealUnionNotOne as "TextII.idealUnionNotOne"

/--
`TextII.chainUnionProper C : (∀ I ∈ C, TextII.ProperIdeal I) → IsChain (fun I J : Set R => I ≤ J) C → C.Nonempty → TextII.ProperIdeal (⋃₀ C)`

`TextII.chainUnionProper C hP hC hne` は、零の所属に `hne` を、加法の閉性に `hC` を使います。各イデアルが真であることは `hP` が保証します。
-/
TheoremDoc TextII.chainUnionProper as "TextII.chainUnionProper"

/--
`TextII.idealUnionBound C J : J ∈ C → J ⊆ ⋃₀ C`

`TextII.idealUnionBound C J hJ` は可換環 `R` 上の任意の集合族で使えます。`J` を合併への所属の証人にします。
-/
TheoremDoc TextII.idealUnionBound as "TextII.idealUnionBound"

/--
`TextII.nonChainUnionNotIdeal : ¬ TextII.ProperIdeal (TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3)`

`TextII.nonChainUnionNotIdeal` は、包含で比較できない二つのイデアルの和集合を調べる例です。和集合とイデアルの和の違いに注意します。
-/
TheoremDoc TextII.nonChainUnionNotIdeal as "TextII.nonChainUnionNotIdeal"

/--
`TextII.idealChainBound C : C ⊆ TextII.properIdeals → IsChain (fun I J : Set R => I ≤ J) C → ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M`

`[CommRing R]` と `[Nontrivial R]` のもとで `TextII.idealChainBound` を `zorn_le₀` に渡します。非空の鎖には合併を、空の鎖には零イデアルを使います。
-/
TheoremDoc TextII.idealChainBound as "TextII.idealChainBound"

/--
`TextII.maximalProperIdeal (R := R) : ∃ M : Set R, Maximal TextII.ProperIdeal M`

`[CommRing R]` と `[Nontrivial R]` を仮定します。得られた `hM` について、`hM.1` で真のイデアルであること、`hM.2` で極大性を使えます。
-/
TheoremDoc TextII.maximalProperIdeal as "TextII.maximalProperIdeal"

/--
`IsChain r C = (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → x ≠ y → r x y ∨ r y x)`

`hC hx hy hne` は異なる二元を比較します。`r` が反射的なら `hC.total hx hy` を使って等しい場合も含められます。
-/
DefinitionDoc IsChain as "IsChain"

/--
`Maximal P m = (P m ∧ ∀ ⦃x⦄, P x → m ≤ x → x ≤ m)`

`hM.1` は `P m`、`hM.2 hx hmx` は `x ≤ m` を与えます。比較できない元があっても構いません。
-/
DefinitionDoc Maximal as "Maximal"

/--
`IsChain.total hC : x ∈ C → y ∈ C → r x y ∨ r y x`

`[Std.Refl r]` があれば `hC.total hx hy` で比較できます。二元が一致する場合は反射性で補えます。
-/
TheoremDoc IsChain.total as "IsChain.total"

/--
`Set.Finite.exists_maximal hfin : S.Nonempty → ∃ m, Maximal (fun x => x ∈ S) m`

前順序上の有限集合に `Set.Finite.exists_maximal hfin hne` を使います。`hfin : S.Finite` と非空性で十分で、すべての元を比較する必要はありません。
-/
TheoremDoc Set.Finite.exists_maximal as "Set.Finite.exists_maximal"

/--
`zorn_le₀ S : (∀ C ⊆ S, IsChain (fun x y => x ≤ y) C → ∃ u ∈ S, ∀ x ∈ C, x ≤ u) → ∃ m, Maximal (fun x => x ∈ S) m`

前順序のもとで `apply zorn_le₀ S` とすると、空の鎖を含むすべての鎖に `S` 内の上界を与える目標が残ります。
-/
TheoremDoc zorn_le₀ as "zorn_le₀"

/--
`Set.mem_sUnion : x ∈ ⋃₀ C ↔ ∃ J ∈ C, x ∈ J`

`Set.mem_sUnion.mp hx` は所属先と二つの所属証明を取り出します。逆向きでは `Set.mem_sUnion.mpr ⟨J, hJ, hxJ⟩` とまとめます。
-/
TheoremDoc Set.mem_sUnion as "Set.mem_sUnion"
