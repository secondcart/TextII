import Game.Topics.NaturalConstruction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

open Set

namespace TextII
set_option autoImplicit false

abbrev IntPair := ℕ × ℕ

def intRel (p q : IntPair) : Prop := p.1 + q.2 = p.2 + q.1

theorem intRel_iff (p q : IntPair) : intRel p q ↔ p.1 + q.2 = p.2 + q.1 := Iff.rfl

theorem intPairExample : TextII.intRel (3, 1) (5, 3) := by
  rw [TextII.intRel_iff]
  norm_num

theorem intRelRefl (p : TextII.IntPair) : TextII.intRel p p := by
  rw [TextII.intRel_iff]
  exact Nat.add_comm p.1 p.2

theorem intRelSymm (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  rw [TextII.intRel_iff] at h
  rw [TextII.intRel_iff]
  omega

theorem intRelTrans (p q r : TextII.IntPair) (hpq : TextII.intRel p q) (hqr : TextII.intRel q r) : TextII.intRel p r := by
  rw [TextII.intRel_iff] at hpq
  rw [TextII.intRel_iff] at hqr
  rw [TextII.intRel_iff]
  omega

def intSetoid : Setoid IntPair where
  r := intRel
  iseqv := ⟨intRelRefl, fun h => intRelSymm _ _ h, fun h₁ h₂ => intRelTrans _ _ _ h₁ h₂⟩

abbrev MyInt := Quotient intSetoid

def mkInt (p : IntPair) : MyInt := Quotient.mk intSetoid p

theorem intMkEqOfRel (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.mkInt p = TextII.mkInt q := by
  exact Quotient.sound h

theorem intRelOfMkEq (p q : TextII.IntPair) (h : TextII.mkInt p = TextII.mkInt q) : TextII.intRel p q := by
  exact Quotient.exact h

theorem intExampleOne : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  apply TextII.intMkEqOfRel
  exact TextII.intPairExample

theorem intExampleTwo : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  apply TextII.intMkEqOfRel
  change 0 + 5 = 3 + 2
  norm_num

def intAddPair (p q : IntPair) : IntPair := (p.1 + q.1, p.2 + q.2)

theorem intAddRespect (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q') := by
  change p.1 + p'.2 = p.2 + p'.1 at hp
  change q.1 + q'.2 = q.2 + q'.1 at hq
  change (p.1 + q.1) + (p'.2 + q'.2) = (p.2 + q.2) + (p'.1 + q'.1)
  omega

def intAdd (x y : MyInt) : MyInt :=
  Quotient.liftOn₂ x y (fun p q => mkInt (intAddPair p q))
    (fun p q p' q' hp hq => Quotient.sound (intAddRespect p q p' q' hp hq))

theorem intAddMk : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  rfl

theorem intAddFive : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  rw [TextII.intAddMk]
  apply TextII.intMkEqOfRel
  change 7 + 0 = 2 + 5
  norm_num

def intMulPair (p q : IntPair) : IntPair := (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)

theorem intMulLeft (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  change p.1 + p'.2 = p.2 + p'.1 at h
  change (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2)
  have hl : (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 + p'.2) * q.1 + (p.2 + p'.1) * q.2 := by ring
  have hr : (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2) = (p.2 + p'.1) * q.1 + (p.1 + p'.2) * q.2 := by ring
  rw [hl, hr, h]

theorem intMulPairComm (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  apply Prod.ext
  change p.1 * q.1 + p.2 * q.2 = q.1 * p.1 + q.2 * p.2
  ring
  change p.1 * q.2 + p.2 * q.1 = q.1 * p.2 + q.2 * p.1
  ring

theorem intMulRespect (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q') := by
  apply TextII.intRelTrans _ (TextII.intMulPair p' q) _
  exact TextII.intMulLeft p p' q hp
  rw [TextII.intMulPairComm p' q, TextII.intMulPairComm p' q']
  exact TextII.intMulLeft q q' p' hq

def intMul (x y : MyInt) : MyInt :=
  Quotient.liftOn₂ x y (fun p q => mkInt (intMulPair p q))
    (fun p q p' q' hp hq => Quotient.sound (intMulRespect p q p' q' hp hq))

theorem intMulMk : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9) := by
  rfl

theorem intNegRespect (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  change p.1 + q.2 = p.2 + q.1 at h
  change p.2 + q.1 = p.1 + q.2
  exact h.symm

def intNeg (x : MyInt) : MyInt := Quotient.liftOn x
  (fun p => mkInt (p.2, p.1)) (fun p q h => Quotient.sound (intNegRespect p q h))

theorem intNegMk : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  rfl

abbrev RatPair := ℤ × {b : ℤ // b ≠ 0}

def frac (a b : ℤ) (hb : b ≠ 0) : RatPair := (a, ⟨b, hb⟩)

theorem fracDen (p : TextII.RatPair) : p.2.val ≠ 0 := by
  exact p.2.property

def ratRel (p q : RatPair) : Prop := p.1 * q.2.val = p.2.val * q.1

theorem ratRelRefl (p : TextII.RatPair) : TextII.ratRel p p := by
  change p.1 * p.2.val = p.2.val * p.1
  ring

theorem ratRelSymm (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  change p.1 * q.2.val = p.2.val * q.1 at h
  change q.1 * p.2.val = q.2.val * p.1
  linear_combination -h

theorem ratRelTrans (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  change p.1 * q.2.val = p.2.val * q.1 at hp
  change q.1 * r.2.val = q.2.val * r.1 at hq
  change p.1 * r.2.val = p.2.val * r.1
  apply mul_right_cancel₀ q.2.property
  linear_combination r.2.val * hp + p.2.val * hq

def ratSetoid : Setoid RatPair where
  r := ratRel
  iseqv := ⟨ratRelRefl, fun h => ratRelSymm _ _ h, fun h₁ h₂ => ratRelTrans _ _ _ h₁ h₂⟩

abbrev MyRat := Quotient ratSetoid

def mkRat (p : RatPair) : MyRat := Quotient.mk ratSetoid p

theorem halfEq : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  apply Quotient.sound
  change (1 : ℤ) * 4 = 2 * 2
  norm_num

def rawRatRel (p q : ℤ × ℤ) : Prop := p.1 * q.2 = p.2 * q.1

theorem rawRatFirst : TextII.rawRatRel (1, 1) (0, 0) := by
  change (1 : ℤ) * 0 = 1 * 0
  norm_num

theorem rawRatSecond : TextII.rawRatRel (0, 0) (2, 1) := by
  change (0 : ℤ) * 1 = 0 * 2
  norm_num

theorem rawRatNotTrans : ¬ TextII.RelTrans TextII.rawRatRel := by
  intro h
  have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond
  change (1 : ℤ) * 1 = 1 * 2 at he
  norm_num at he

def ratAddPair (p q : RatPair) : RatPair :=
  (p.1 * q.2.val + p.2.val * q.1, ⟨p.2.val * q.2.val, mul_ne_zero p.2.property q.2.property⟩)

def ratMulPair (p q : RatPair) : RatPair :=
  (p.1 * q.1, ⟨p.2.val * q.2.val, mul_ne_zero p.2.property q.2.property⟩)

theorem ratAddLeft (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  change p.1 * p'.2.val = p.2.val * p'.1 at hp
  change (p.1 * q.2.val + p.2.val * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.2.val + p'.2.val * q.1)
  linear_combination (q.2.val ^ 2) * hp

theorem ratAddRight (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  change q.1 * q'.2.val = q.2.val * q'.1 at hq
  change (p.1 * q.2.val + p.2.val * q.1) * (p.2.val * q'.2.val) = (p.2.val * q.2.val) * (p.1 * q'.2.val + p.2.val * q'.1)
  linear_combination (p.2.val ^ 2) * hq

theorem ratAddRespect (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratAddPair p' q) _
  exact TextII.ratAddLeft p p' q hp
  exact TextII.ratAddRight p' q q' hq

theorem ratMulLeft (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  change p.1 * p'.2.val = p.2.val * p'.1 at hp
  change (p.1 * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.1)
  linear_combination (q.1 * q.2.val) * hp

theorem ratMulRight (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  change q.1 * q'.2.val = q.2.val * q'.1 at hq
  change (p.1 * q.1) * (p.2.val * q'.2.val) = (p.2.val * q.2.val) * (p.1 * q'.1)
  linear_combination (p.1 * p.2.val) * hq

theorem ratMulRespect (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _
  exact TextII.ratMulLeft p p' q hp
  exact TextII.ratMulRight p' q q' hq

def ratAdd (x y : MyRat) : MyRat := Quotient.liftOn₂ x y
  (fun p q => mkRat (ratAddPair p q))
  (fun p q p' q' hp hq => Quotient.sound (ratAddRespect p q p' q' hp hq))

def ratMul (x y : MyRat) : MyRat := Quotient.liftOn₂ x y
  (fun p q => mkRat (ratMulPair p q))
  (fun p q p' q' hp hq => Quotient.sound (ratMulRespect p q p' q' hp hq))

theorem ratAddHalf : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (4 : ℤ) * 1 = 4 * 1
  norm_num

theorem ratMulHalf : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (2 : ℤ) * 1 = 2 * 1
  norm_num

def RatCauchy (q : ℕ → ℚ) : Prop := ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |q m - q n| < ε

abbrev CauchySeq := {q : ℕ → ℚ // RatCauchy q}

theorem constCauchy (a : ℚ) : TextII.RatCauchy (fun _ => a) := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro m n hm hn
  change |a - a| < ε
  simp only [sub_self, abs_zero]
  exact hε

def constSeq (a : ℚ) : CauchySeq := ⟨fun _ => a, constCauchy a⟩

def seqRel (q r : CauchySeq) : Prop := ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |q.val n - r.val n| < ε

theorem seqRelRefl (q : TextII.CauchySeq) : TextII.seqRel q q := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n hn
  simp only [sub_self, abs_zero]
  exact hε

theorem seqRelSymm (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.seqRel r q := by
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  rw [abs_sub_comm (r.val n) (q.val n)]
  exact hN n hn

theorem halfErrorBound (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  have ht := abs_sub_le a b c
  linarith

theorem seqRelTrans (q r s : TextII.CauchySeq) (hqr : TextII.seqRel q r) (hrs : TextII.seqRel r s) : TextII.seqRel q s := by
  intro ε hε
  have hh : 0 < ε / 2 := by linarith
  rcases hqr (ε / 2) hh with ⟨N₁, h₁⟩
  rcases hrs (ε / 2) hh with ⟨N₂, h₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have ha := h₁ n (le_trans (le_max_left N₁ N₂) hn)
  have hb := h₂ n (le_trans (le_max_right N₁ N₂) hn)
  exact TextII.halfErrorBound (q.val n) (r.val n) (s.val n) ε ha hb

def seqSetoid : Setoid CauchySeq where
  r := seqRel
  iseqv := ⟨seqRelRefl, fun h => seqRelSymm _ _ h, fun h₁ h₂ => seqRelTrans _ _ _ h₁ h₂⟩

abbrev MyReal := Quotient seqSetoid

def mkReal (q : CauchySeq) : MyReal := Quotient.mk seqSetoid q

theorem seqMkEq (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.mkReal q = TextII.mkReal r := by
  exact Quotient.sound h

def recip (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

def nearOne (n : ℕ) : ℚ := 1 + recip n

theorem recipSmall (ε : ℚ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |TextII.recip n| < ε := by
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hc : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hd : 0 < (n : ℚ) + 1 := by positivity
  have hpos : 0 ≤ TextII.recip n := by unfold TextII.recip; positivity
  rw [abs_of_nonneg hpos]
  unfold TextII.recip
  apply (div_lt_iff₀ hd).mpr
  have he := (div_lt_iff₀ hε).mp hN
  nlinarith [mul_nonneg hε.le (show 0 ≤ (n : ℚ) - (N : ℚ) by linarith)]

theorem nearOneCauchy : TextII.RatCauchy TextII.nearOne := by
  intro ε hε
  rcases TextII.recipSmall (ε / 2) (by linarith) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro m n hm hn
  have ha := hN m hm
  have hb := hN n hn
  have he : TextII.nearOne m - TextII.nearOne n = TextII.recip m - TextII.recip n := by unfold TextII.nearOne; ring
  rw [he]
  have ht := abs_sub_le (TextII.recip m) 0 (TextII.recip n)
  rw [sub_zero, zero_sub, abs_neg] at ht
  linarith

def nearOneSeq : CauchySeq := ⟨nearOne, nearOneCauchy⟩

theorem nearOneRel : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  intro ε hε
  rcases TextII.recipSmall ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  change |1 - (1 + TextII.recip n)| < ε
  have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring
  rw [he, abs_neg]
  exact hN n hn

theorem nearOneSame : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  exact TextII.seqMkEq _ _ TextII.nearOneRel

theorem constNotRel (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  intro h
  have hd : q - r ≠ 0 := sub_ne_zero.mpr hne
  have hp : 0 < |q - r| := abs_pos.mpr hd
  rcases h |q - r| hp with ⟨N, hN⟩
  have he := hN N (le_refl N)
  change |q - r| < |q - r| at he
  exact (lt_irrefl _) he

def IsCut (A : Set ℚ) : Prop := A.Nonempty ∧ (∃ x : ℚ, x ∉ A) ∧
  (∀ x ∈ A, ∀ y : ℚ, y < x → y ∈ A) ∧ (∀ x ∈ A, ∃ y ∈ A, x < y)

def rationalCut (r : ℚ) : Set ℚ := {q | q < r}

theorem rationalCutNonempty (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  refine ⟨r - 1, ?_⟩
  change r - 1 < r
  linarith

theorem rationalCutProper (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  refine ⟨r, ?_⟩
  change ¬ r < r
  exact lt_irrefl r

theorem rationalCutDownward (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  intro x hx y hy
  change x < r at hx
  change y < r
  exact lt_trans hy hx

theorem rationalCutLarger (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  intro x hx
  change x < r at hx
  refine ⟨(x + r) / 2, ?_, ?_⟩
  change (x + r) / 2 < r
  linarith
  linarith

theorem rationalCutIsCut (r : ℚ) : TextII.IsCut (TextII.rationalCut r) := by
  exact ⟨TextII.rationalCutNonempty r, TextII.rationalCutProper r, TextII.rationalCutDownward r, TextII.rationalCutLarger r⟩

theorem cutTwoLarger : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  exact TextII.rationalCutLarger 2

theorem closedRayNotCut (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  intro h
  have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r
  rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩
  change y ≤ r at hy
  exact (not_lt_of_ge hy) hlt

def sqrtCut : Set ℚ := {q | q ≤ 0 ∨ q ^ 2 < 2}

theorem sqrtCutNonempty : TextII.sqrtCut.Nonempty := by
  refine ⟨0, ?_⟩
  change (0 : ℚ) ≤ 0 ∨ (0 : ℚ) ^ 2 < 2
  left
  exact le_refl 0

theorem sqrtCutProper : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  refine ⟨2, ?_⟩
  change ¬ ((2 : ℚ) ≤ 0 ∨ (2 : ℚ) ^ 2 < 2)
  norm_num

theorem sqrtCutDownward : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  intro x hx y hy
  change x ≤ 0 ∨ x ^ 2 < 2 at hx
  change y ≤ 0 ∨ y ^ 2 < 2
  by_cases h : y ≤ 0
  exact Or.inl h
  right
  have hx0 : 0 < x := by linarith
  have hs := hx.resolve_left (not_le_of_gt hx0)
  nlinarith [mul_pos (show 0 < x - y by linarith) (show 0 < x + y by linarith)]

def sqrtStep (q : ℚ) : ℚ := (2 * q + 2) / (q + 2)

theorem sqrtStepDiff (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring

theorem sqrtStepSquare (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring

theorem sqrtStepLarger (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  have he := TextII.sqrtStepDiff q h
  have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)
  linarith

theorem sqrtStepBelow (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  have he := TextII.sqrtStepSquare q h
  have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

theorem sqrtCutLarger : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r := by
  intro q hq
  change q ≤ 0 ∨ q ^ 2 < 2 at hq
  by_cases h : q ≤ 0
  refine ⟨1, ?_, ?_⟩
  change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2
  norm_num
  linarith
  have hp : 0 < q := lt_of_not_ge h
  have hs := hq.resolve_left h
  refine ⟨TextII.sqrtStep q, ?_, ?_⟩
  change TextII.sqrtStep q ≤ 0 ∨ (TextII.sqrtStep q) ^ 2 < 2
  exact Or.inr (TextII.sqrtStepBelow q hp hs)
  exact TextII.sqrtStepLarger q hp hs

theorem sqrtCutIsCut : TextII.IsCut TextII.sqrtCut := by
  exact ⟨TextII.sqrtCutNonempty, TextII.sqrtCutProper, TextII.sqrtCutDownward, TextII.sqrtCutLarger⟩

theorem sqrtCutUpper (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  intro x hx
  change x ≤ 0 ∨ x ^ 2 < 2 at hx
  rcases hx with h | h
  linarith
  by_contra hn
  have hlt : s < x := lt_of_not_ge hn
  nlinarith [mul_pos (show 0 < x - s by linarith) (show 0 < x + s by linarith)]

theorem sqrtStepAbove (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2 := by
  have hp : 0 < TextII.sqrtStep s := by unfold TextII.sqrtStep; positivity
  have hd := TextII.sqrtStepDiff s hs
  have hn : (2 - s ^ 2) / (s + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have he := TextII.sqrtStepSquare s hs
  have hpos : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := div_pos (by linarith) (by positivity)
  exact ⟨hp, by linarith, by linarith⟩

theorem sqrtCutNoSup (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB TextII.sqrtCut s := by
  intro h
  rcases h with ⟨s, hs⟩
  have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num
  have hle : (1 : ℚ) ≤ s := hs.1 h1
  have hp : 0 < s := by linarith
  by_cases hlt : s ^ 2 < 2
  have hm : TextII.sqrtStep s ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow s hp hlt)
  exact (not_lt_of_ge (hs.1 hm)) (TextII.sqrtStepLarger s hp hlt)
  have hgt : 2 < s ^ 2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hNoSquare s))
  rcases TextII.sqrtStepAbove s hp hgt with ⟨hp', hlt', hsq'⟩
  have hub : TextII.sqrtStep s ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ hp' hsq'
  exact (not_lt_of_ge (hs.2 hub)) hlt'

def natToMyInt (n : ℕ) : MyInt := mkInt (n, 0)

theorem natToMyIntInj : Function.Injective TextII.natToMyInt := by
  intro n m h
  have hr := TextII.intRelOfMkEq (n, 0) (m, 0) h
  change n + 0 = 0 + m at hr
  omega

def intToMyRat (a : ℤ) : MyRat := mkRat (frac a 1 (by norm_num))

theorem intToMyRatInj : Function.Injective TextII.intToMyRat := by
  intro a b h
  change TextII.mkRat (TextII.frac a 1 (by norm_num)) = TextII.mkRat (TextII.frac b 1 (by norm_num)) at h
  have hr : TextII.ratRel (TextII.frac a 1 (by norm_num)) (TextII.frac b 1 (by norm_num)) := Quotient.exact h
  change a * 1 = 1 * b at hr
  simp only [mul_one, one_mul] at hr
  exact hr

def ratToMyReal (a : ℚ) : MyReal := mkReal (constSeq a)

theorem ratToMyRealInj : Function.Injective TextII.ratToMyReal := by
  intro q r h
  by_contra hne
  have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h
  exact TextII.constNotRel q r hne hr

end TextII

/-- 形式的な差を表す自然数の組。 -/
DefinitionDoc TextII.IntPair as "TextII.IntPair"
/-- 交差和が等しいことを表す整数の同値関係。 -/
DefinitionDoc TextII.intRel as "TextII.intRel"
/-- 整数の同値関係を備えた Setoid。 -/
DefinitionDoc TextII.intSetoid as "TextII.intSetoid"
/-- 自然数の組の同値類からなる型。 -/
DefinitionDoc TextII.MyInt as "TextII.MyInt"
/-- 代表元から整数の同値類を作る。 -/
DefinitionDoc TextII.mkInt as "TextII.mkInt"
/-- 代表元の成分ごとの加法。 -/
DefinitionDoc TextII.intAddPair as "TextII.intAddPair"
/-- 代表元によらない整数の加法。Quotient.liftOn₂ を使用。 -/
DefinitionDoc TextII.intAdd as "TextII.intAdd"
/-- 形式的な差の積を自然数だけで表現する。 -/
DefinitionDoc TextII.intMulPair as "TextII.intMulPair"
/-- 商型上の整数の乗法。 -/
DefinitionDoc TextII.intMul as "TextII.intMul"
/-- 商型上の符号反転。 -/
DefinitionDoc TextII.intNeg as "TextII.intNeg"
/-- 分母が非零の整数の組。 -/
DefinitionDoc TextII.RatPair as "TextII.RatPair"
/-- 非零の証明とともに分数の代表元を作る。 -/
DefinitionDoc TextII.frac as "TextII.frac"
/-- 交差積の等しさ。 -/
DefinitionDoc TextII.ratRel as "TextII.ratRel"
/-- 非零分母を持つ分数の Setoid。 -/
DefinitionDoc TextII.ratSetoid as "TextII.ratSetoid"
/-- 形式的な分数の同値類。 -/
DefinitionDoc TextII.MyRat as "TextII.MyRat"
/-- 分数の同値類を作る。 -/
DefinitionDoc TextII.mkRat as "TextII.mkRat"
/-- 分母零を許してしまった関係。 -/
DefinitionDoc TextII.rawRatRel as "TextII.rawRatRel"
/-- 分数の加法の代表元。分母の積も非零。 -/
DefinitionDoc TextII.ratAddPair as "TextII.ratAddPair"
/-- 分数の乗法の代表元。 -/
DefinitionDoc TextII.ratMulPair as "TextII.ratMulPair"
/-- 商型上の有理数の加法。 -/
DefinitionDoc TextII.ratAdd as "TextII.ratAdd"
/-- 商型上の有理数の乗法。 -/
DefinitionDoc TextII.ratMul as "TextII.ratMul"
/-- 極限を指定せず十分先の二項の差を評価する。 -/
DefinitionDoc TextII.RatCauchy as "TextII.RatCauchy"
/-- 有理Cauchy列の部分型。 -/
DefinitionDoc TextII.CauchySeq as "TextII.CauchySeq"
/-- 定数列をCauchy列の部分型に入れる。 -/
DefinitionDoc TextII.constSeq as "TextII.constSeq"
/-- 二つの列の同じ添字の差が0に近づくこと。 -/
DefinitionDoc TextII.seqRel as "TextII.seqRel"
/-- Cauchy列の同値関係をまとめる。 -/
DefinitionDoc TextII.seqSetoid as "TextII.seqSetoid"
/-- 有理Cauchy列の同値類からなる型。 -/
DefinitionDoc TextII.MyReal as "TextII.MyReal"
/-- Cauchy列から同値類を作る。 -/
DefinitionDoc TextII.mkReal as "TextII.mkReal"
/-- 0始まりに合わせた逆数列。 -/
DefinitionDoc TextII.recip as "TextII.recip"
/-- 1に近づく有理数列。 -/
DefinitionDoc TextII.nearOne as "TextII.nearOne"
/-- 1に近づくCauchy列。 -/
DefinitionDoc TextII.nearOneSeq as "TextII.nearOneSeq"
/-- 非空・真部分集合・下方閉性・最大元なしの四条件。 -/
DefinitionDoc TextII.IsCut as "TextII.IsCut"
/-- 有理数 r より小さい有理数の集合。 -/
DefinitionDoc TextII.rationalCut as "TextII.rationalCut"
/-- 平方根2に対応する切断。実数の平方根を使わない。 -/
DefinitionDoc TextII.sqrtCut as "TextII.sqrtCut"
/-- 平方根の切断の内部でより大きい元を作る有理式。 -/
DefinitionDoc TextII.sqrtStep as "TextII.sqrtStep"
/-- 自然数を形式的な差に送る。 -/
DefinitionDoc TextII.natToMyInt as "TextII.natToMyInt"
/-- 整数を分母1の分数に送る。 -/
DefinitionDoc TextII.intToMyRat as "TextII.intToMyRat"
/-- 有理数を定数列の同値類に送る。 -/
DefinitionDoc TextII.ratToMyReal as "TextII.ratToMyReal"
/-- 二つの商型の代表元を取り、代表元によらない証明を添えて演算を定義する。 -/
DefinitionDoc Quotient.liftOn₂ as "Quotient.liftOn₂"
/-- 代表元に依存しない単項写像を商型に移す。 -/
DefinitionDoc Quotient.liftOn as "Quotient.liftOn"
/-- 上界のうち最小であること。 -/
DefinitionDoc IsLUB as "IsLUB"
/-- 形式的な差の同値性。 -/
TheoremDoc TextII.intPairExample as "TextII.intPairExample"
/-- 整数の関係：反射性。 -/
TheoremDoc TextII.intRelRefl as "TextII.intRelRefl"
/-- 整数の関係：対称性。 -/
TheoremDoc TextII.intRelSymm as "TextII.intRelSymm"
/-- 整数の関係：推移性。 -/
TheoremDoc TextII.intRelTrans as "TextII.intRelTrans"
/-- 同値関係から商型の等号。 -/
TheoremDoc TextII.intMkEqOfRel as "TextII.intMkEqOfRel"
/-- 商型の等号から同値関係。 -/
TheoremDoc TextII.intRelOfMkEq as "TextII.intRelOfMkEq"
/-- 演習26.3(1)-A：整数2の二つの表現。 -/
TheoremDoc TextII.intExampleOne as "TextII.intExampleOne"
/-- 演習26.3(1)-B：整数−3の二つの表現。 -/
TheoremDoc TextII.intExampleTwo as "TextII.intExampleTwo"
/-- 整数加法は代表元によらない。 -/
TheoremDoc TextII.intAddRespect as "TextII.intAddRespect"
/-- 商型上の加法の計算。 -/
TheoremDoc TextII.intAddMk as "TextII.intAddMk"
/-- 加法の結果を整数5として表す。 -/
TheoremDoc TextII.intAddFive as "TextII.intAddFive"
/-- 演習26.3(2)-A：第一代表元の取り替え。 -/
TheoremDoc TextII.intMulLeft as "TextII.intMulLeft"
/-- 代表元の乗法は可換。 -/
TheoremDoc TextII.intMulPairComm as "TextII.intMulPairComm"
/-- 演習26.3(2)-B：両方の代表元を取り替える。 -/
TheoremDoc TextII.intMulRespect as "TextII.intMulRespect"
/-- 商型上の乗法の計算。 -/
TheoremDoc TextII.intMulMk as "TextII.intMulMk"
/-- 符号の反転も代表元によらない。 -/
TheoremDoc TextII.intNegRespect as "TextII.intNegRespect"
/-- 整数の符号を反転する。 -/
TheoremDoc TextII.intNegMk as "TextII.intNegMk"
/-- 分母の非零条件。 -/
TheoremDoc TextII.fracDen as "TextII.fracDen"
/-- 有理数の関係：反射性。 -/
TheoremDoc TextII.ratRelRefl as "TextII.ratRelRefl"
/-- 有理数の関係：対称性。 -/
TheoremDoc TextII.ratRelSymm as "TextII.ratRelSymm"
/-- 有理数の関係：非零分母による消去。 -/
TheoremDoc TextII.ratRelTrans as "TextII.ratRelTrans"
/-- 演習26.3(3)-A：1/2と2/4の一致。 -/
TheoremDoc TextII.halfEq as "TextII.halfEq"
/-- 反例の準備：第一の関係。 -/
TheoremDoc TextII.rawRatFirst as "TextII.rawRatFirst"
/-- 反例の準備：第二の関係。 -/
TheoremDoc TextII.rawRatSecond as "TextII.rawRatSecond"
/-- 演習26.3(3)-B：分母零を許すと推移性が壊れる。 -/
TheoremDoc TextII.rawRatNotTrans as "TextII.rawRatNotTrans"
/-- 発展：有理数の加法と第一代表元。 -/
TheoremDoc TextII.ratAddLeft as "TextII.ratAddLeft"
/-- 発展：有理数の加法と第二代表元。 -/
TheoremDoc TextII.ratAddRight as "TextII.ratAddRight"
/-- 有理数の加法は代表元によらない。 -/
TheoremDoc TextII.ratAddRespect as "TextII.ratAddRespect"
/-- 発展：有理数の乗法と第一代表元。 -/
TheoremDoc TextII.ratMulLeft as "TextII.ratMulLeft"
/-- 発展：有理数の乗法と第二代表元。 -/
TheoremDoc TextII.ratMulRight as "TextII.ratMulRight"
/-- 有理数の乗法は代表元によらない。 -/
TheoremDoc TextII.ratMulRespect as "TextII.ratMulRespect"
/-- 商型上の有理数：1/2+1/2。 -/
TheoremDoc TextII.ratAddHalf as "TextII.ratAddHalf"
/-- 商型上の有理数：1/2×2/1。 -/
TheoremDoc TextII.ratMulHalf as "TextII.ratMulHalf"
/-- 定数列はCauchy列。 -/
TheoremDoc TextII.constCauchy as "TextII.constCauchy"
/-- Cauchy列の関係：反射性。 -/
TheoremDoc TextII.seqRelRefl as "TextII.seqRelRefl"
/-- Cauchy列の関係：対称性。 -/
TheoremDoc TextII.seqRelSymm as "TextII.seqRelSymm"
/-- 誤差を半分ずつに分ける。 -/
TheoremDoc TextII.halfErrorBound as "TextII.halfErrorBound"
/-- Cauchy列の関係：推移性。 -/
TheoremDoc TextII.seqRelTrans as "TextII.seqRelTrans"
/-- Cauchy列の同値性から商型の等号。 -/
TheoremDoc TextII.seqMkEq as "TextII.seqMkEq"
/-- 逆数は任意の正の誤差より小さくなる。 -/
TheoremDoc TextII.recipSmall as "TextII.recipSmall"
/-- 例26.1：1に近づく列はCauchy列。 -/
TheoremDoc TextII.nearOneCauchy as "TextII.nearOneCauchy"
/-- 例26.1：定数列1と近似列は同値。 -/
TheoremDoc TextII.nearOneRel as "TextII.nearOneRel"
/-- 異なるCauchy列が同じ実数を表す。 -/
TheoremDoc TextII.nearOneSame as "TextII.nearOneSame"
/-- 演習26.3(4)：異なる定数列は同値でない。 -/
TheoremDoc TextII.constNotRel as "TextII.constNotRel"
/-- 有理数の切断：非空。 -/
TheoremDoc TextII.rationalCutNonempty as "TextII.rationalCutNonempty"
/-- 有理数の切断：全体ではない。 -/
TheoremDoc TextII.rationalCutProper as "TextII.rationalCutProper"
/-- 有理数の切断：下方閉性。 -/
TheoremDoc TextII.rationalCutDownward as "TextII.rationalCutDownward"
/-- 有理数の切断：さらに大きい元。 -/
TheoremDoc TextII.rationalCutLarger as "TextII.rationalCutLarger"
/-- 例26.2：四条件を組み合わせる。 -/
TheoremDoc TextII.rationalCutIsCut as "TextII.rationalCutIsCut"
/-- 演習26.3(5)-A：2未満の集合に最大元がない。 -/
TheoremDoc TextII.cutTwoLarger as "TextII.cutTwoLarger"
/-- 演習26.3(5)-B：閉じた下方集合は切断でない。 -/
TheoremDoc TextII.closedRayNotCut as "TextII.closedRayNotCut"
/-- 平方根の切断：非空。 -/
TheoremDoc TextII.sqrtCutNonempty as "TextII.sqrtCutNonempty"
/-- 平方根の切断：真部分集合。 -/
TheoremDoc TextII.sqrtCutProper as "TextII.sqrtCutProper"
/-- 演習26.3(6)：平方根の切断は下に閉じている。 -/
TheoremDoc TextII.sqrtCutDownward as "TextII.sqrtCutDownward"
/-- 発展：更新式と元の差。 -/
TheoremDoc TextII.sqrtStepDiff as "TextII.sqrtStepDiff"
/-- 発展：更新式の平方。 -/
TheoremDoc TextII.sqrtStepSquare as "TextII.sqrtStepSquare"
/-- 更新式は元より大きい。 -/
TheoremDoc TextII.sqrtStepLarger as "TextII.sqrtStepLarger"
/-- 更新式の平方も2未満。 -/
TheoremDoc TextII.sqrtStepBelow as "TextII.sqrtStepBelow"
/-- 平方根の切断には最大元がない。 -/
TheoremDoc TextII.sqrtCutLarger as "TextII.sqrtCutLarger"
/-- 平方根2に対応するDedekind切断。 -/
TheoremDoc TextII.sqrtCutIsCut as "TextII.sqrtCutIsCut"
/-- 有理数の切断：上界の条件。 -/
TheoremDoc TextII.sqrtCutUpper as "TextII.sqrtCutUpper"
/-- 平方が2より大きいときの更新式。 -/
TheoremDoc TextII.sqrtStepAbove as "TextII.sqrtStepAbove"
/-- 発展：有理数には上限が存在しない。 -/
TheoremDoc TextII.sqrtCutNoSup as "TextII.sqrtCutNoSup"
/-- 自然数から自作整数への単射。 -/
TheoremDoc TextII.natToMyIntInj as "TextII.natToMyIntInj"
/-- 整数から自作有理数への単射。 -/
TheoremDoc TextII.intToMyRatInj as "TextII.intToMyRatInj"
/-- 有理数から自作実数への単射。 -/
TheoremDoc TextII.ratToMyRealInj as "TextII.ratToMyRealInj"
/-- 非零の右因子を消去する。 -/
TheoremDoc mul_right_cancel₀ as "mul_right_cancel₀"
/-- 差の絶対値の三角不等式。 -/
TheoremDoc abs_sub_le as "abs_sub_le"
/-- 差の絶対値は順序を交換しても等しい。 -/
TheoremDoc abs_sub_comm as "abs_sub_comm"
/-- 順序対の各成分が等しければ順序対が等しい。 -/
TheoremDoc Prod.ext as "Prod.ext"
/-- 負の数を正の数で割ると負。 -/
TheoremDoc div_neg_of_neg_of_pos as "div_neg_of_neg_of_pos"
/-- 仮定の等式を指定された係数倍して足し、多項式として目標の等式と一致することを確認する。 -/
TacticDoc «linear_combination»
/-- 非零分母の証明を用いて分母を払う。 -/
TacticDoc «field_simp»

/-- 形式的な差の同値性を自然数の等式に展開します。 -/
TheoremDoc TextII.intRel_iff as "TextII.intRel_iff"
