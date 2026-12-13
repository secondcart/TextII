import Game.Topics.SetOperations
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace TextII

/-- 実数 t を添字とする一点集合。 -/
def singletonFamily (t : ℝ) : Set ℝ := {t}

/-- 全体集合 U に相対的な和集合。 -/
def relUnion {α ι : Type*} (U : Set α) (A : ι → Set α) : Set α :=
  {x | x ∈ U ∧ ∃ i, x ∈ A i}

/-- 全体集合 U に相対的な共通部分。 -/
def relInter {α ι : Type*} (U : Set α) (A : ι → Set α) : Set α :=
  {x | x ∈ U ∧ ∀ i, x ∈ A i}

/-- 第4ワールドの正の自然数の部分型を再利用する。 -/
abbrev PositiveIndex := PosNat

/-- 正の自然数 n に対する実数の半径 1/n。 -/
noncomputable def radius (n : PositiveIndex) : ℝ := 1 / (n.val : ℝ)

noncomputable def centeredOpen (n : PositiveIndex) : Set ℝ := Set.Ioo (-radius n) (radius n)
noncomputable def positiveOpen (n : PositiveIndex) : Set ℝ := Set.Ioo 0 (radius n)
def closedFamily (n : PositiveIndex) : Set ℝ := Set.Icc (-(n.val : ℝ)) (n.val : ℝ)
def rayFamily (n : PositiveIndex) : Set ℝ := Set.Ici (n.val : ℝ)

/-- 正の自然数に関するArchimedes性。 -/
theorem existsPositiveIndexGt (x : ℝ) : ∃ n : TextII.PositiveIndex, x < (n.val : ℝ) := by
  rcases exists_nat_gt x with ⟨k, hk⟩
  have hpos : 0 < k + 1 := Nat.zero_lt_succ k
  refine ⟨⟨k + 1, hpos⟩, ?_⟩
  change x < ((k + 1 : ℕ) : ℝ)
  rw [Nat.cast_succ]
  linarith

/-- 正の添字を実数として扱う。 -/
theorem indexCastPos (n : TextII.PositiveIndex) : 0 < (n.val : ℝ) := by
  exact Nat.cast_pos.mpr n.property

/-- 半径 1/n は正である。 -/
theorem radiusPos (n : TextII.PositiveIndex) : 0 < TextII.radius n := by
  change 0 < 1 / (n.val : ℝ)
  have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n
  apply div_pos
  norm_num
  exact hn

/-- 任意の正の実数より小さい 1/n を選ぶ。 -/
theorem existsRadiusLt (r : ℝ) (hr : 0 < r) : ∃ n : TextII.PositiveIndex, TextII.radius n < r := by
  rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩
  have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n
  have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn
  refine ⟨n, ?_⟩
  change 1 / (n.val : ℝ) < r
  apply (div_lt_iff₀ hnpos).mpr
  rw [mul_comm r (n.val : ℝ)]
  exact hmul

/-- 例8.1前半：原点を中心とする開区間の共通部分。 -/
theorem centeredOpenInter : (⋂ n, TextII.centeredOpen n) = ({0} : Set ℝ) := by
  ext x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  intro hall
  by_contra hne
  have hp : 0 < |x| := abs_pos.mpr hne
  rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩
  have hx := hall n
  change -TextII.radius n < x ∧ x < TextII.radius n at hx
  have habs : |x| < TextII.radius n := abs_lt.mpr hx
  linarith
  intro hx
  subst x
  intro n
  change -TextII.radius n < 0 ∧ 0 < TextII.radius n
  have hp := TextII.radiusPos n
  constructor
  linarith
  exact hp

/-- 例8.1後半：正の開区間の共通部分は空。 -/
theorem positiveOpenInter : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ) := by
  ext x
  rw [Set.mem_iInter]
  change (∀ n, x ∈ TextII.positiveOpen n) ↔ False
  constructor
  intro hall
  rcases TextII.existsPositiveIndexGt 0 with ⟨k, hk⟩
  have h1 := hall k
  change 0 < x ∧ x < TextII.radius k at h1
  rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩
  have hx := hall n
  change 0 < x ∧ x < TextII.radius n at hx
  linarith [hx.2]
  intro hf
  exact False.elim hf

/-- 無限個のDe Morgan：和集合の補集合。 -/
theorem complIUnion {α ι : Type*} (A : ι → Set α) : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  ext x
  change (¬ (x ∈ (⋃ i, A i))) ↔ x ∈ (⋂ i, (A i)ᶜ)
  rw [Set.mem_iUnion, Set.mem_iInter]
  change (¬ (∃ i, x ∈ A i)) ↔ ∀ i, x ∉ A i
  constructor
  intro h
  intro i hi
  exact h ⟨i, hi⟩
  intro h hex
  rcases hex with ⟨i, hi⟩
  exact h i hi

/-- 無限個のDe Morgan：共通部分の補集合。 -/
theorem complIInter {α ι : Type*} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  ext x
  change (¬ (x ∈ (⋂ i, A i))) ↔ x ∈ (⋃ i, (A i)ᶜ)
  rw [Set.mem_iInter, Set.mem_iUnion]
  change (¬ (∀ i, x ∈ A i)) ↔ ∃ i, x ∉ A i
  exact TextII.notAll (fun i => x ∈ A i)

/-- 全体集合 U に関するDe Morgan：第一式。 -/
theorem relativeComplUnion {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i) := by
  ext x
  change (x ∈ U ∧ ¬ (x ∈ U ∧ ∃ i, x ∈ A i)) ↔ (x ∈ U ∧ ∀ i, x ∈ U ∧ x ∉ A i)
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  refine ⟨hu, ?_⟩
  intro i
  refine ⟨hu, ?_⟩
  intro hi
  exact hn ⟨hu, ⟨i, hi⟩⟩
  intro h
  rcases h with ⟨hu, hall⟩
  refine ⟨hu, ?_⟩
  intro hex
  rcases hex with ⟨_, i, hi⟩
  exact (hall i).2 hi

/-- 全体集合 U に関するDe Morgan：第二式。 -/
theorem relativeComplInter {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i) := by
  ext x
  change (x ∈ U ∧ ¬ (x ∈ U ∧ ∀ i, x ∈ A i)) ↔ (x ∈ U ∧ ∃ i, x ∈ U ∧ x ∉ A i)
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  refine ⟨hu, ?_⟩
  have hbad : ¬ (∀ i, x ∈ A i) := fun hall => hn ⟨hu, hall⟩
  rcases (TextII.notAll (fun i => x ∈ A i)).mp hbad with ⟨i, hi⟩
  exact ⟨i, hu, hi⟩
  intro h
  rcases h with ⟨hu, i, _, hi⟩
  refine ⟨hu, ?_⟩
  intro hall
  exact hi (hall.2 i)

end TextII

/-- 添字 t に一点集合 {t} を対応させる。 -/
DefinitionDoc TextII.singletonFamily as "TextII.singletonFamily"
/-- 添字付き和集合の所属と存在量化の同値。 -/
TheoremDoc Set.mem_iUnion as "Set.mem_iUnion"
/-- 添字付き共通部分の所属と全称量化の同値。 -/
TheoremDoc Set.mem_iInter as "Set.mem_iInter"
/-- 元を持たない型であることを表す型クラス。 -/
DefinitionDoc IsEmpty as "IsEmpty"
/-- 空の型の元を仮定すると False が従う。 -/
TheoremDoc IsEmpty.false as "IsEmpty.false"
/-- U への所属とある添字への所属を要求する。 -/
DefinitionDoc TextII.relUnion as "TextII.relUnion"
/-- U への所属と全添字への所属を要求する。 -/
DefinitionDoc TextII.relInter as "TextII.relInter"
/-- 任意の実数より大きい自然数が存在する。 -/
TheoremDoc exists_nat_gt as "exists_nat_gt"
/-- 正の自然数の部分型。PosNat の別名。 -/
DefinitionDoc TextII.PositiveIndex as "TextII.PositiveIndex"
/-- 自然数の後者を型変換すると型変換した元に1を加えたものになる。 -/
TheoremDoc Nat.cast_succ as "Nat.cast_succ"
/-- 自然数の正性と型変換先での正性の同値。 -/
TheoremDoc Nat.cast_pos as "Nat.cast_pos"
/-- 正の自然数に関するArchimedes性。 -/
TheoremDoc TextII.existsPositiveIndexGt as "TextII.existsPositiveIndexGt"
/-- 正の添字 n に対して実数 1/n を与える。 -/
DefinitionDoc TextII.radius as "TextII.radius"
/-- 二つの正の数の商は正。 -/
TheoremDoc div_pos as "div_pos"
/-- 正の添字を実数として扱う。 -/
TheoremDoc TextII.indexCastPos as "TextII.indexCastPos"
/-- 正の分母を払う不等式の同値。 -/
TheoremDoc div_lt_iff₀ as "div_lt_iff₀"
/-- 積の交換法則。 -/
TheoremDoc mul_comm as "mul_comm"
/-- 半径 1/n は正である。 -/
TheoremDoc TextII.radiusPos as "TextII.radiusPos"
/-- 原点を中心とする半径 1/n の開区間。 -/
DefinitionDoc TextII.centeredOpen as "TextII.centeredOpen"
/-- 絶対値が正であることと元が0でないことの同値。 -/
TheoremDoc abs_pos as "abs_pos"
/-- 絶対値の上界と両側の厳密不等式の同値。 -/
TheoremDoc abs_lt as "abs_lt"
/-- 任意の正の実数より小さい 1/n を選ぶ。 -/
TheoremDoc TextII.existsRadiusLt as "TextII.existsRadiusLt"
/-- 0 と 1/n の間の開区間。 -/
DefinitionDoc TextII.positiveOpen as "TextII.positiveOpen"
/-- 例8.1前半：原点を中心とする開区間の共通部分。 -/
TheoremDoc TextII.centeredOpenInter as "TextII.centeredOpenInter"
/-- 例8.1後半：正の開区間の共通部分は空。 -/
TheoremDoc TextII.positiveOpenInter as "TextII.positiveOpenInter"
/-- 無限個のDe Morgan：和集合の補集合。 -/
TheoremDoc TextII.complIUnion as "TextII.complIUnion"
/-- 無限個のDe Morgan：共通部分の補集合。 -/
TheoremDoc TextII.complIInter as "TextII.complIInter"
/-- 全体集合 U に関するDe Morgan：第一式。 -/
TheoremDoc TextII.relativeComplUnion as "TextII.relativeComplUnion"
/-- 両端を含む閉区間。 -/
DefinitionDoc Set.Icc as "Set.Icc"
/-- 閉区間 [-n,n] の集合族。 -/
DefinitionDoc TextII.closedFamily as "TextII.closedFamily"
/-- 全体集合 U に関するDe Morgan：第二式。 -/
TheoremDoc TextII.relativeComplInter as "TextII.relativeComplInter"
/-- 下端を含む半無限区間。 -/
DefinitionDoc Set.Ici as "Set.Ici"
/-- 半無限区間 [n,∞) の集合族。 -/
DefinitionDoc TextII.rayFamily as "TextII.rayFamily"
