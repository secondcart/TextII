import Game.Topics.AdvancedExercises

open Set
namespace TextII

-- 商型の除去原理を直接利用する別解。
example {α β : Type*} (s : Setoid α) (f : α → β)
    (h : ∀ a b : α, s.r a b → f a = f b)
    (hf : ∀ a b : α, f a = f b → s.r a b) :
    Function.Injective (TextII.descend s f h) := by
  intro x y
  refine Quotient.inductionOn x ?_
  intro a
  refine Quotient.inductionOn y ?_
  intro b hab
  change f a = f b at hab
  exact Quotient.sound (hf a b hab)

-- 列には 1 が二度現れるが、集合で数えると 3 個になる。
#eval ([1, 3, 1, 5] : List ℕ).toFinset.card

example : ([1, 3, 1, 5] : List ℕ).toFinset = {1, 3, 5} := by
  decide

#check TextII.descendInjIff
#check TextII.descendSurjIff
#check TextII.finiteSubsetsCountable
#check TextII.planeLineSameSize
#print axioms TextII.finiteSubsetsCountable
#print axioms TextII.planeLineSameSize


namespace AdvancedReview

/- 第5問。二点の第一成分と第二成分を組み合わせても集合の中に残ることは、
直積の形に書けるための必要十分条件です。空集合にも同じ証明が使えます。 -/
theorem productCriterion {α β : Type*} (C : Set (α × β)) :
    (∃ S : Set α, ∃ T : Set β, C = S ×ˢ T) ↔
      ∀ a a' b b', (a, b) ∈ C → (a', b') ∈ C → (a, b') ∈ C := by
  constructor
  · rintro ⟨S, T, rfl⟩
    exact productCross S T
  · intro cross
    refine ⟨{a | ∃ b, (a, b) ∈ C}, {b | ∃ a, (a, b) ∈ C}, ?_⟩
    ext ⟨a, b⟩
    constructor
    · intro h
      exact ⟨⟨b, h⟩, ⟨a, h⟩⟩
    · rintro ⟨⟨b', h⟩, ⟨a', h'⟩⟩
      exact cross a a' b' b h h'

-- 四点の全ての部分集合について、上の条件を直接判定します。
def rectangles : Finset (Finset (Bool × Bool)) :=
  (Finset.univ : Finset (Bool × Bool)).powerset.filter
    (fun C => ∀ a a' b b' : Bool, (a, b) ∈ C → (a', b') ∈ C → (a, b') ∈ C)

example : rectangles.card = 10 := by decide

/- 第23問。有限集合を 1 の立つ桁と見て自然数に送ります。
ここでは二つの集合を一桁ずつ右へずらし、下の桁から比較します。 -/
def encode (S : Finset ℕ) : ℕ := ∑ a ∈ S, 2 ^ a
def up (S : Finset ℕ) := S.image Nat.succ
def down (S : Finset ℕ) := (S.erase 0).image Nat.pred

example : encode {0, 2, 3} = 13 := by decide

theorem encode_up (S : Finset ℕ) : encode (up S) = 2 * encode S := by
  unfold up encode
  rw [Finset.sum_image Nat.succ_injective.injOn, Finset.mul_sum]
  simp only [pow_succ']

theorem encode_odd (S : Finset ℕ) : encode (insert 0 (up S)) = 1 + 2 * encode S := by
  rw [← encode_up]
  have h : 0 ∉ up S := by simp [up]
  simp [encode, Finset.sum_insert h]

theorem mem_down (S : Finset ℕ) (k : ℕ) : k ∈ down S ↔ k + 1 ∈ S := by
  simp only [down, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨m, ⟨hm, hs⟩, rfl⟩
    change m.pred.succ ∈ S
    rwa [Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hm)]
  · intro h
    exact ⟨k+1, ⟨Nat.succ_ne_zero _, h⟩, rfl⟩

theorem split_digit (S : Finset ℕ) :
    encode S = (if 0 ∈ S then 1 else 0) + 2 * encode (down S) := by
  have hu : up (down S) = S.erase 0 := by
    ext k
    cases k <;> simp [up, mem_down]
  by_cases h : 0 ∈ S
  · rw [ite_eq_left h, ← encode_odd, hu, Finset.insert_erase h]
  · rw [ite_eq_right h, zero_add, ← encode_up, hu, Finset.erase_eq_of_notMem h]

theorem encode_injective : Function.Injective encode := by
  intro S T h
  ext k
  induction k generalizing S T with
  | zero =>
    rw [split_digit S, split_digit T] at h
    by_cases hs : 0 ∈ S <;> by_cases ht : 0 ∈ T <;> simp [hs, ht] at h ⊢ <;> omega
  | succ k ih =>
    rw [← mem_down S k, ← mem_down T k]
    apply ih
    rw [split_digit S, split_digit T] at h
    split_ifs at h <;> omega

theorem encode_surjective : Function.Surjective encode := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · exact ⟨∅, by simp [encode, hz]⟩
    obtain ⟨S, hS⟩ := ih (n / 2) (by omega)
    by_cases he : n % 2 = 0
    · exact ⟨up S, by rw [encode_up, hS]; omega⟩
    · exact ⟨insert 0 (up S), by rw [encode_odd, hS]; omega⟩

-- 第21問で確かめた往復を使い、通常の部分集合に戻します。
theorem finiteSubsetCode :
    Function.Bijective (encode ∘ (finiteSubsetToFinset (α := ℕ))) := by
  constructor
  · exact encode_injective.comp (finiteSubsetToFinsetInj ℕ)
  · intro n
    obtain ⟨S, hS⟩ := encode_surjective n
    let T : FiniteSubsets ℕ := ⟨(S : Set ℕ), S.finite_toSet⟩
    have hT : finiteSubsetToFinset T = S := Finset.coe_injective (finiteSubsetRoundtrip T)
    exact ⟨T, by rw [Function.comp_apply, hT, hS]⟩

-- 第31問。紙で指定した六つの有理数を先に使います。
def ratPrefix : List ℚ := [0, 1, -1, 1/2, 2/5, 1/3]

example : ratPrefix.map (fun q => decide (q < 1/3)) =
    [true, false, true, false, false, false] := by norm_num [ratPrefix]
example : ratPrefix.map (fun q => decide (q < 1/2)) =
    [true, false, true, false, true, true] := by norm_num [ratPrefix]

-- 一般の列挙については、下端を含み、上端を含みません。
theorem different_bits {x y : ℝ} (hxy : x < y) (n : ℕ) :
    psi x n ≠ psi y n ↔ x ≤ (ratEnum n : ℝ) ∧ (ratEnum n : ℝ) < y := by
  by_cases hx : (ratEnum n : ℝ) < x
  · rw [psiBitTrue x n hx, psiBitTrue y n (lt_trans hx hxy)]
    simp [not_le.mpr hx]
  · rw [psiBitFalse x n hx]
    by_cases hy : (ratEnum n : ℝ) < y
    · simp [psiBitTrue y n hy, le_of_not_gt hx, hy]
    · simp [psiBitFalse y n hy, hy]

-- 第37問。直線の負の点に届かない単射からも、全単射の存在が得られます。
theorem planeToLine_not_surjective : ¬ Function.Surjective planeToLine := by
  intro h
  obtain ⟨p, hp⟩ := h (-1)
  have hpos : 0 ≤ planeToLine p := (ternaryBounds (interleave (psiPair p))).1
  rw [hp] at hpos
  norm_num at hpos

example : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  have hbij := schroederBernstein _ _ planeToLineInj lineToPlaneInj
  rcases hbij with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

#print axioms TextII.reviewQuotientRangeBijective
#print axioms TextII.quotientRangeEquiv
#print axioms TextII.listToFiniteSet
#print axioms TextII.reviewRatEnumeration
#print axioms TextII.ratEnum
#print axioms TextII.psi
#print axioms TextII.psiInj

end AdvancedReview
end TextII
