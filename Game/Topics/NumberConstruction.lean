import Game.Topics.NaturalConstruction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

open Set

namespace TextII
set_option autoImplicit false

abbrev IntPair := ℕ × ℕ

def intRel (p q : IntPair) : Prop := p.1 + q.2 = p.2 + q.1

theorem intRel_iff {p q : IntPair} : intRel p q ↔ p.1 + q.2 = p.2 + q.1 := Iff.rfl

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
  rw [TextII.intRel_iff]
  norm_num

def intAddPair (p q : IntPair) : IntPair := (p.1 + q.1, p.2 + q.2)

theorem intAddRespect (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q') := by
  rw [TextII.intRel_iff] at hp
  rw [TextII.intRel_iff] at hq
  simp only [TextII.intRel_iff, TextII.intAddPair]
  omega

def intAdd (x y : MyInt) : MyInt :=
  Quotient.liftOn₂ x y (fun p q => mkInt (intAddPair p q))
    (fun p q p' q' hp hq => Quotient.sound (intAddRespect p q p' q' hp hq))

theorem intAddMk : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  rfl

theorem intAddFive : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  rw [TextII.intAddMk]
  apply TextII.intMkEqOfRel
  rw [TextII.intRel_iff]
  norm_num

def intMulPair (p q : IntPair) : IntPair := (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)

theorem intMul_balance (p p' q : IntPair) :
    intRel (intMulPair p q) (intMulPair p' q) ↔
      (p.1 + p'.2) * q.1 + (p.2 + p'.1) * q.2 =
      (p.2 + p'.1) * q.1 + (p.1 + p'.2) * q.2 := by
  simp only [intRel_iff, intMulPair]
  ring_nf

theorem intMulLeft (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  rw [TextII.intRel_iff] at h
  rw [TextII.intMul_balance]
  rw [h]

theorem intMulPairComm (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  apply Prod.ext
  simp only [TextII.intMulPair]
  ring
  simp only [TextII.intMulPair]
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
  rw [TextII.intRel_iff] at h
  rw [TextII.intRel_iff]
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

theorem ratRel_iff {p q : RatPair} : ratRel p q ↔ p.1 * q.2.val = p.2.val * q.1 := Iff.rfl

theorem ratRelRefl (p : TextII.RatPair) : TextII.ratRel p p := by
  rw [TextII.ratRel_iff]
  ring

theorem ratRelSymm (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  rw [TextII.ratRel_iff] at h
  rw [TextII.ratRel_iff]
  linear_combination -h

theorem ratRelTrans (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  rw [TextII.ratRel_iff] at hp
  rw [TextII.ratRel_iff] at hq
  rw [TextII.ratRel_iff]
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
  rw [TextII.ratRel_iff] at hp
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  linear_combination (q.2.val ^ 2) * hp

theorem ratAddRight (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  rw [TextII.ratRel_iff] at hq
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  linear_combination (p.2.val ^ 2) * hq

theorem ratAddRespect (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratAddPair p' q) _
  exact TextII.ratAddLeft p p' q hp
  exact TextII.ratAddRight p' q q' hq

theorem ratMulLeft (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  rw [TextII.ratRel_iff] at hp
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
  linear_combination (q.1 * q.2.val) * hp

theorem ratMulRight (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  rw [TextII.ratRel_iff] at hq
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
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

def constRawSeq (a : ℚ) : ℕ → ℚ := fun _ => a

theorem constCauchy (a : ℚ) : TextII.RatCauchy (TextII.constRawSeq a) := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro m n hm hn
  simp only [TextII.constRawSeq, sub_self, abs_zero]
  exact hε

-- 定数列を組にするのは Cauchy 条件を証明した後です。
-- 自動展開すると、第34問の目標が完成後の組の .2 とそのまま一致します。
@[irreducible] def constSeq (a : ℚ) : CauchySeq := ⟨constRawSeq a, constCauchy a⟩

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
  unfold TextII.constSeq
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
  unfold TextII.constSeq at he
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
  exact lt_irrefl r

theorem rationalCutDownward (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  intro x hx y hy
  exact lt_trans hy hx

theorem rationalCutLarger (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  intro x hx
  change x < r at hx
  refine ⟨(x + r) / 2, ?_, ?_⟩
  change (x + r) / 2 < r
  linarith
  linarith

theorem rationalCutIsCut (r : ℚ) : TextII.IsCut (TextII.rationalCut r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact TextII.rationalCutNonempty r
  exact TextII.rationalCutProper r
  exact TextII.rationalCutDownward r
  exact TextII.rationalCutLarger r

theorem cutTwoLarger : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  exact TextII.rationalCutLarger 2

theorem closedRayNotCut (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  intro h
  have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r
  rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩
  exact (not_lt_of_ge hy) hlt

def sqrtCut : Set ℚ := {q | q ≤ 0 ∨ q ^ 2 < 2}

theorem mem_sqrtCut {x : ℚ} : x ∈ sqrtCut ↔ x ≤ 0 ∨ x ^ 2 < 2 := Iff.rfl

theorem sqrtCutNonempty : TextII.sqrtCut.Nonempty := by
  refine ⟨0, ?_⟩
  rw [TextII.mem_sqrtCut]
  left
  exact le_refl 0

theorem sqrtCutProper : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  refine ⟨2, ?_⟩
  rw [TextII.mem_sqrtCut]
  norm_num

theorem sqrtCutDownward : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  intro x hx y hy
  rw [TextII.mem_sqrtCut] at hx
  rw [TextII.mem_sqrtCut]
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
  rw [TextII.mem_sqrtCut] at hq
  by_cases h : q ≤ 0
  refine ⟨1, ?_, ?_⟩
  rw [TextII.mem_sqrtCut]
  norm_num
  linarith
  have hp : 0 < q := lt_of_not_ge h
  have hs := hq.resolve_left h
  refine ⟨TextII.sqrtStep q, ?_, ?_⟩
  rw [TextII.mem_sqrtCut]
  exact Or.inr (TextII.sqrtStepBelow q hp hs)
  exact TextII.sqrtStepLarger q hp hs

theorem sqrtCutIsCut : TextII.IsCut TextII.sqrtCut := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact TextII.sqrtCutNonempty
  exact TextII.sqrtCutProper
  exact TextII.sqrtCutDownward
  exact TextII.sqrtCutLarger

theorem sqrtCutUpper (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  intro x hx
  rw [TextII.mem_sqrtCut] at hx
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
  unfold TextII.intToMyRat at h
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

/--
`TextII.IntPair = (ℕ × ℕ)`

自然数二つで形式的な差を表します。`p.1` を足す分、`p.2` を引く分と読み、負の整数も扱えます。
-/
DefinitionDoc TextII.IntPair as "TextII.IntPair"

/--
`TextII.intRel (a, b) (c, d) ↔ a + d = b + c`

差を計算せずに交差和を比較します。`(0, 3)` と `(2, 5)` は両方の和が 5 になり、負の数も区別できます。
-/
DefinitionDoc TextII.intRel as "TextII.intRel"

/--
`TextII.intSetoid : Setoid TextII.IntPair`

関係 `TextII.intSetoid.r p q` は `TextII.intRel p q` です。反射性・対称性・推移性の証明と一緒に商型に渡します。
-/
DefinitionDoc TextII.intSetoid as "TextII.intSetoid"

/--
`TextII.MyInt = Quotient TextII.intSetoid`

組を交差和の条件でまとめた型です。`TextII.mkInt (0, 1)` はこの型での −1 を表します。
-/
DefinitionDoc TextII.MyInt as "TextII.MyInt"

/--
`TextII.mkInt p = Quotient.mk TextII.intSetoid p`

`p` をその同値類に送ります。代表元の一致まで示さなくても、`TextII.intMkEqOfRel` で類の等号を示せます。
-/
DefinitionDoc TextII.mkInt as "TextII.mkInt"

/--
`TextII.intAddPair (a, b) (c, d) = (a + c, b + d)`

足す分どうし、引く分どうしをまとめます。`TextII.intAddPair (3, 1) (4, 1)` は `(7, 2)` です。
-/
DefinitionDoc TextII.intAddPair as "TextII.intAddPair"

/--
`TextII.intAdd (TextII.mkInt p) (TextII.mkInt q) = TextII.mkInt (TextII.intAddPair p q)`

代表元での加法を `Quotient.liftOn₂` で類の上に移しました。代表元を替えてもよい根拠は `TextII.intAddRespect` です。
-/
DefinitionDoc TextII.intAdd as "TextII.intAdd"

/--
`TextII.intMulPair (a, b) (c, d) = (a * c + b * d, a * d + b * c)`

二つの差の積を展開し、加える項を第一成分、引く項を第二成分に集めます。`simp only [TextII.intMulPair]` で成分を確認できます。
-/
DefinitionDoc TextII.intMulPair as "TextII.intMulPair"

/--
`TextII.intMul (TextII.mkInt p) (TextII.mkInt q) = TextII.mkInt (TextII.intMulPair p q)`

`TextII.intMulRespect` によって二つの類の積が決まります。結果を別の組で表したいときは `TextII.intMkEqOfRel` で比較します。
-/
DefinitionDoc TextII.intMul as "TextII.intMul"

/--
`TextII.intNeg (TextII.mkInt (a, b)) = TextII.mkInt (b, a)`

符号を反転するには成分を入れ替えます。入力は一つなので `Quotient.liftOn` を使います。
-/
DefinitionDoc TextII.intNeg as "TextII.intNeg"

/--
`TextII.RatPair = (ℤ × {b : ℤ // b ≠ 0})`

`p.1` が分子、`p.2.val` が分母です。`p.2.property` は分母を掛けた等式からその因子を消すときに使います。
-/
DefinitionDoc TextII.RatPair as "TextII.RatPair"

/--
`TextII.frac a b hb = (a, ⟨b, hb⟩)`

例は `TextII.frac 1 2 (by norm_num)` です。`hb` は分母の条件を保証し、値の比較には分子と分母だけを使います。
-/
DefinitionDoc TextII.frac as "TextII.frac"

/--
`TextII.ratRel p q ↔ p.1 * q.2.val = p.2.val * q.1`

分子と相手の分母を掛けて比較します。`rw [TextII.ratRel_iff] at h` で仮定を整数の等式に直します。
-/
DefinitionDoc TextII.ratRel as "TextII.ratRel"

/--
`TextII.ratSetoid : Setoid TextII.RatPair`

`TextII.ratSetoid.r p q` は交差積による関係 `TextII.ratRel p q` です。推移性の証明では途中の分母が 0 でないことを使います。
-/
DefinitionDoc TextII.ratSetoid as "TextII.ratSetoid"

/--
`TextII.MyRat = Quotient TextII.ratSetoid`

同じ比を表す組をまとめます。`TextII.mkRat` を通すと、約分前後の組が同じ元になります。
-/
DefinitionDoc TextII.MyRat as "TextII.MyRat"

/--
`TextII.mkRat p = Quotient.mk TextII.ratSetoid p`

`apply Quotient.sound` で類の等号を交差積の比較に移せます。逆向きは `Quotient.exact` です。
-/
DefinitionDoc TextII.mkRat as "TextII.mkRat"

/--
`TextII.rawRatRel (a, b) (c, d) = (a * d = b * c)`

`TextII.ratRel` と違い、分母を制限しない実験用の関係です。`(0, 0)` を途中に置くと推移性の問題が見えます。
-/
DefinitionDoc TextII.rawRatRel as "TextII.rawRatRel"

/--
`TextII.ratAddPair p q = TextII.frac (p.1 * q.2.val + p.2.val * q.1) (p.2.val * q.2.val) (mul_ne_zero p.2.property q.2.property)`

共通分母を積にして通分します。`mul_ne_zero` に二つの分母の条件を渡すと新しい分母の条件が得られます。
-/
DefinitionDoc TextII.ratAddPair as "TextII.ratAddPair"

/--
`TextII.ratMulPair p q = TextII.frac (p.1 * q.1) (p.2.val * q.2.val) (mul_ne_zero p.2.property q.2.property)`

分子どうしと分母どうしを掛けます。`simp only [TextII.ratMulPair]` で積の成分を取り出せます。
-/
DefinitionDoc TextII.ratMulPair as "TextII.ratMulPair"

/--
`TextII.ratAdd (TextII.mkRat p) (TextII.mkRat q) = TextII.mkRat (TextII.ratAddPair p q)`

`TextII.ratAddRespect` によって通分の結果の類は代表元に依存しません。結果を簡単な分数と比較するには `Quotient.sound` が使えます。
-/
DefinitionDoc TextII.ratAdd as "TextII.ratAdd"

/--
`TextII.ratMul (TextII.mkRat p) (TextII.mkRat q) = TextII.mkRat (TextII.ratMulPair p q)`

`TextII.ratMulRespect` によって積を商型に移します。計算した組を約分しなくても、交差積を比較すれば類の等号が分かります。
-/
DefinitionDoc TextII.ratMul as "TextII.ratMul"

/--
`TextII.RatCauchy q = (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |q m - q n| < ε)`

`h ε hε` から、以後のどの二項にも使える一つの番号 `N` を取り出します。極限の値は条件に現れません。
-/
DefinitionDoc TextII.RatCauchy as "TextII.RatCauchy"

/--
`TextII.CauchySeq = {q : ℕ → ℚ // TextII.RatCauchy q}`

`q.val n` は第 n 項、`q.property` は Cauchy 条件の証明です。画面では `q.val` を `↑q` と表示することがあります。
-/
DefinitionDoc TextII.CauchySeq as "TextII.CauchySeq"

/--
`TextII.constRawSeq a n = a`

`TextII.constRawSeq a : ℕ → ℚ` はどの番号にも同じ有理数を返します。`simp only [TextII.constRawSeq]` で各項をその値に直せます。
-/
DefinitionDoc TextII.constRawSeq as "TextII.constRawSeq"

/--
`TextII.constSeq a = (⟨TextII.constRawSeq a, TextII.constCauchy a⟩ : TextII.CauchySeq)`

`↑(TextII.constSeq a)` は組のうち数列の部分です。`unfold TextII.constSeq` で組を開くと、数列と Cauchy 条件の証明を確認できます。
-/
DefinitionDoc TextII.constSeq as "TextII.constSeq"

/--
`TextII.seqRel q r = (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |q.val n - r.val n| < ε)`

`TextII.RatCauchy` は一列の二項を比べます。こちらは二列の同じ番号の項を比べ、差が 0 に近づくことを要求します。
-/
DefinitionDoc TextII.seqRel as "TextII.seqRel"

/--
`TextII.seqSetoid : Setoid TextII.CauchySeq`

`TextII.seqSetoid.r q r` は `TextII.seqRel q r` です。推移性には三角不等式と、二つの条件が同時に成立する開始番号を使います。
-/
DefinitionDoc TextII.seqSetoid as "TextII.seqSetoid"

/--
`TextII.MyReal = Quotient TextII.seqSetoid`

有理 Cauchy 列の同値類の型です。`TextII.mkReal` に渡す列が違っていても、項の差が 0 に近づけば同じ元になります。
-/
DefinitionDoc TextII.MyReal as "TextII.MyReal"

/--
`TextII.mkReal q = Quotient.mk TextII.seqSetoid q`

`TextII.seqMkEq q r h` で、二列の差についての証明 `h` を実数の等式に移せます。
-/
DefinitionDoc TextII.mkReal as "TextII.mkReal"

/--
`TextII.recip n = 1 / ((n : ℚ) + 1)`

最初の項は `TextII.recip 0 = 1` です。分母が正なので、`div_lt_iff₀` で誤差との比較から分母を払えます。
-/
DefinitionDoc TextII.recip as "TextII.recip"

/--
`TextII.nearOne n = 1 + TextII.recip n`

`unfold TextII.nearOne` で、二項を引くと 1 が消え、逆数の差だけが残ることが分かります。
-/
DefinitionDoc TextII.nearOne as "TextII.nearOne"

/--
`TextII.nearOneSeq = ⟨TextII.nearOne, TextII.nearOneCauchy⟩`

数列と `TextII.nearOneCauchy` の証明を一組にしたので、`TextII.mkReal` に渡せます。
-/
DefinitionDoc TextII.nearOneSeq as "TextII.nearOneSeq"

/--
`TextII.IsCut A = (A.Nonempty ∧ (∃ x : ℚ, x ∉ A) ∧ (∀ x ∈ A, ∀ y : ℚ, y < x → y ∈ A) ∧ (∀ x ∈ A, ∃ y ∈ A, x < y))`

`h.1` は非空、`h.2.1` は外の元の存在、`h.2.2.1` は下方閉性、`h.2.2.2` は各元より大きい元があることです。
-/
DefinitionDoc TextII.IsCut as "TextII.IsCut"

/--
`TextII.rationalCut r = {q : ℚ | q < r}`

`hx : x ∈ TextII.rationalCut r` は `change x < r at hx` で端点との比較に直せます。端点自身は含みません。
-/
DefinitionDoc TextII.rationalCut as "TextII.rationalCut"

/--
`TextII.sqrtCut = {q : ℚ | q ≤ 0 ∨ q ^ 2 < 2}`

`rw [TextII.mem_sqrtCut]` で所属を二つの場合に分けられます。絶対値が大きい負の有理数も含めるため、左の条件が必要です。
-/
DefinitionDoc TextII.sqrtCut as "TextII.sqrtCut"

/--
`TextII.sqrtStep q = (2 * q + 2) / (q + 2)`

`0 < q` のとき、`TextII.sqrtStepDiff` は動く向きを、`TextII.sqrtStepSquare` は平方が 2 のどちら側にあるかを教えます。
-/
DefinitionDoc TextII.sqrtStep as "TextII.sqrtStep"

/--
`TextII.natToMyInt n = TextII.mkInt (n, 0)`

引く数を 0 に固定します。像が等しければ `TextII.intRelOfMkEq` で自然数の等式に戻せます。
-/
DefinitionDoc TextII.natToMyInt as "TextII.natToMyInt"

/--
`TextII.intToMyRat a = TextII.mkRat (TextII.frac a 1 (by norm_num))`

分母を 1 に固定します。`unfold TextII.intToMyRat at h` の後、`Quotient.exact h` で交差積を比較できます。
-/
DefinitionDoc TextII.intToMyRat as "TextII.intToMyRat"

/--
`TextII.ratToMyReal a = TextII.mkReal (TextII.constSeq a)`

同じ値を繰り返す列の類に送ります。`TextII.constNotRel` によって異なる値を区別できます。
-/
DefinitionDoc TextII.ratToMyReal as "TextII.ratToMyReal"

/--
`Quotient.liftOn₂ x y f h : γ`

`x = ⟦a⟧`、`y = ⟦b⟧` なら結果は `f a b` です。`h` では `a ≈ a′` と `b ≈ b′` から `f a b = f a′ b′` を示し、二つの代表元の取り替えを正当化します。
-/
DefinitionDoc Quotient.liftOn₂ as "Quotient.liftOn₂"

/--
`Quotient.liftOn x f h : β`

代表元が `a` なら値は `f a` です。`h : ∀ a b, a ≈ b → f a = f b` が必要です。符号の反転のような一変数の演算で使います。
-/
DefinitionDoc Quotient.liftOn as "Quotient.liftOn"

/--
`IsLUB A s = (s ∈ upperBounds A ∧ ∀ u ∈ upperBounds A, s ≤ u)`

`hs : IsLUB A s` のもとで `hs.1 hx` は元が上限以下であること、`hs.2 hu` は上限がどの上界以下でもあることを示します。
-/
DefinitionDoc IsLUB as "IsLUB"

/--
`TextII.intPairExample : TextII.intRel (3, 1) (5, 3)`

`TextII.intPairExample` は、交差和を計算済みの具体例です。`TextII.intMkEqOfRel` に渡すと商型での等式になります。
-/
TheoremDoc TextII.intPairExample as "TextII.intPairExample"

/--
`TextII.intRelRefl p : TextII.intRel p p`

`TextII.intRelRefl p` は同じ組を二度使う場合の証明です。交差和の二項の順序を交換しています。
-/
TheoremDoc TextII.intRelRefl as "TextII.intRelRefl"

/--
`TextII.intRelSymm p q : TextII.intRel p q → TextII.intRel q p`

`TextII.intRelSymm p q h` で、与えられた同値関係の向きを反転できます。
-/
TheoremDoc TextII.intRelSymm as "TextII.intRelSymm"

/--
`TextII.intRelTrans p q r : TextII.intRel p q → TextII.intRel q r → TextII.intRel p r`

`TextII.intRelTrans p q r hpq hqr` で中間の組 `q` を消します。`apply` で使うときは中間の組を指定します。
-/
TheoremDoc TextII.intRelTrans as "TextII.intRelTrans"

/--
`TextII.intMkEqOfRel p q : TextII.intRel p q → TextII.mkInt p = TextII.mkInt q`

`apply TextII.intMkEqOfRel` で二つの類が等しいという目標を代表元の交差和の問題に移します。
-/
TheoremDoc TextII.intMkEqOfRel as "TextII.intMkEqOfRel"

/--
`TextII.intRelOfMkEq p q : TextII.mkInt p = TextII.mkInt q → TextII.intRel p q`

`TextII.intRelOfMkEq p q h` は、類の等式 `h` から代表元の関係を復元します。代表元そのものは異なっていても構いません。
-/
TheoremDoc TextII.intRelOfMkEq as "TextII.intRelOfMkEq"

/--
`TextII.intExampleOne : TextII.mkInt (3, 1) = TextII.mkInt (5, 3)`

`rw [TextII.intExampleOne]` で整数 2 を表す組を取り替えられます。各成分が同じだけ増えています。
-/
TheoremDoc TextII.intExampleOne as "TextII.intExampleOne"

/--
`TextII.intExampleTwo : TextII.mkInt (0, 3) = TextII.mkInt (2, 5)`

`TextII.intExampleTwo` は `(0, 3)` と `(2, 5)` が同じ負の整数を表す例です。自然数での引き算は使いません。
-/
TheoremDoc TextII.intExampleTwo as "TextII.intExampleTwo"

/--
`TextII.intAddRespect p q p' q' : TextII.intRel p p' → TextII.intRel q q' → TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q')`

`TextII.intAddRespect p q p' q' hp hq` で二つの交差和の等式から和の同値性を得ます。加法を商型に移すときに使います。
-/
TheoremDoc TextII.intAddRespect as "TextII.intAddRespect"

/--
`TextII.intAddMk : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2)`

`rw [TextII.intAddMk]` で二つの類の和を計算した組に置き換えます。この段階では成分に共通する分を残します。
-/
TheoremDoc TextII.intAddMk as "TextII.intAddMk"

/--
`TextII.intAddFive : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0)`

`TextII.intAddFive` は和を引く分が 0 の組で表した結果です。成分ごとの和の結果 `(7, 2)` と同じ類です。
-/
TheoremDoc TextII.intAddFive as "TextII.intAddFive"

/--
`TextII.intMulLeft p p' q : TextII.intRel p p' → TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q)`

`TextII.intMulLeft p p' q h` は第二因子を固定して第一因子を取り替えます。第二因子を替えるには先に可換性を使えます。
-/
TheoremDoc TextII.intMulLeft as "TextII.intMulLeft"

/--
`TextII.intMulPairComm p q : TextII.intMulPair p q = TextII.intMulPair q p`

`rw [TextII.intMulPairComm p q]` で因子を交換します。類に移す前に、組の二成分がそれぞれ一致します。
-/
TheoremDoc TextII.intMulPairComm as "TextII.intMulPairComm"

/--
`TextII.intMulRespect p q p' q' : TextII.intRel p p' → TextII.intRel q q' → TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q')`

`TextII.intMulRespect p q p' q' hp hq` は二つの因子を順に取り替えた結果です。`Quotient.sound` に渡すと積の類の等号になります。
-/
TheoremDoc TextII.intMulRespect as "TextII.intMulRespect"

/--
`TextII.intMulMk : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9)`

`TextII.intMulMk` は 2 と −3 の積を `(3, 9)` で表します。各成分は自然数のままです。
-/
TheoremDoc TextII.intMulMk as "TextII.intMulMk"

/--
`TextII.intNegRespect p q : TextII.intRel p q → TextII.intRel (p.2, p.1) (q.2, q.1)`

`TextII.intNegRespect p q h` は成分の交換後も同値だと保証します。交差和の等式を左右反転して使います。
-/
TheoremDoc TextII.intNegRespect as "TextII.intNegRespect"

/--
`TextII.intNegMk : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3)`

`TextII.intNegMk` では `(3, 1)` の成分を交換し、2 の反数を表します。
-/
TheoremDoc TextII.intNegMk as "TextII.intNegMk"

/--
`TextII.fracDen p : p.2.val ≠ 0`

`TextII.fracDen p` で分母が 0 でないことを取り出します。`mul_right_cancel₀` の最初の引数に使えます。
-/
TheoremDoc TextII.fracDen as "TextII.fracDen"

/--
`TextII.ratRelRefl p : TextII.ratRel p p`

`TextII.ratRelRefl p` は分子と分母の積の順序を交換した等式から得られます。
-/
TheoremDoc TextII.ratRelRefl as "TextII.ratRelRefl"

/--
`TextII.ratRelSymm p q : TextII.ratRel p q → TextII.ratRel q p`

`TextII.ratRelSymm p q h` は比の等しさを逆に読みます。分母の符号の制限は要りません。
-/
TheoremDoc TextII.ratRelSymm as "TextII.ratRelSymm"

/--
`TextII.ratRelTrans p q r : TextII.ratRel p q → TextII.ratRel q r → TextII.ratRel p r`

`TextII.ratRelTrans p q r hp hq` は二つの交差積の等式から中間の分母 `q.2.val` を消し、両端の関係を与えます。
-/
TheoremDoc TextII.ratRelTrans as "TextII.ratRelTrans"

/--
`TextII.halfEq : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num))`

`TextII.halfEq` を使うと、分子と分母をともに 2 倍した代表元に置き換えられます。
-/
TheoremDoc TextII.halfEq as "TextII.halfEq"

/--
`TextII.rawRatFirst : TextII.rawRatRel (1, 1) (0, 0)`

`TextII.rawRatFirst` は推移性への反例の前半です。`(0, 0)` の両成分がどちらの積も 0 にします。
-/
TheoremDoc TextII.rawRatFirst as "TextII.rawRatFirst"

/--
`TextII.rawRatSecond : TextII.rawRatRel (0, 0) (2, 1)`

`TextII.rawRatSecond` は反例の後半です。`TextII.rawRatFirst` と共通の組を介して異なる比が結び付きます。
-/
TheoremDoc TextII.rawRatSecond as "TextII.rawRatSecond"

/--
`TextII.rawRatNotTrans : ¬ TextII.RelTrans TextII.rawRatRel`

仮に `h : TextII.RelTrans TextII.rawRatRel` なら、`TextII.rawRatNotTrans h` は矛盾です。分母が 0 の組を許したことが原因です。
-/
TheoremDoc TextII.rawRatNotTrans as "TextII.rawRatNotTrans"

/--
`TextII.ratAddLeft p p' q : TextII.ratRel p p' → TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q)`

`TextII.ratAddLeft p p' q hp` では `q` を固定します。通分後の等式には固定した分母の平方が掛かります。
-/
TheoremDoc TextII.ratAddLeft as "TextII.ratAddLeft"

/--
`TextII.ratAddRight p q q' : TextII.ratRel q q' → TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q')`

`TextII.ratAddRight p q q' hq` は第一項を固定して第二項だけを取り替えます。
-/
TheoremDoc TextII.ratAddRight as "TextII.ratAddRight"

/--
`TextII.ratAddRespect p q p' q' : TextII.ratRel p p' → TextII.ratRel q q' → TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q')`

`TextII.ratAddRespect p q p' q' hp hq` で通分の結果が同値だと分かります。途中の組は `TextII.ratAddPair p' q` です。
-/
TheoremDoc TextII.ratAddRespect as "TextII.ratAddRespect"

/--
`TextII.ratMulLeft p p' q : TextII.ratRel p p' → TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q)`

`TextII.ratMulLeft p p' q hp` では、交差積の等式の両辺に `q` の分子と分母の積を掛けます。
-/
TheoremDoc TextII.ratMulLeft as "TextII.ratMulLeft"

/--
`TextII.ratMulRight p q q' : TextII.ratRel q q' → TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q')`

`TextII.ratMulRight p q q' hq` は第一因子が 0 を表していても使えます。第一因子による割り算はありません。
-/
TheoremDoc TextII.ratMulRight as "TextII.ratMulRight"

/--
`TextII.ratMulRespect p q p' q' : TextII.ratRel p p' → TextII.ratRel q q' → TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q')`

`TextII.ratMulRespect p q p' q' hp hq` は各因子を替える二つの関係を、`TextII.ratRelTrans` でつないだ結果です。
-/
TheoremDoc TextII.ratMulRespect as "TextII.ratMulRespect"

/--
`TextII.ratAddHalf : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num))`

`TextII.ratAddHalf` は通分した結果 4/4 が 1/1 と同じ類になる計算です。`Quotient.sound` で交差積に帰着できます。
-/
TheoremDoc TextII.ratAddHalf as "TextII.ratAddHalf"

/--
`TextII.ratMulHalf : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num))`

`TextII.ratMulHalf` は積の代表元 2/2 と 1/1 の類を比較します。`TextII.ratMul` で割り算をせず積を作れます。
-/
TheoremDoc TextII.ratMulHalf as "TextII.ratMulHalf"

/--
`TextII.constCauchy a : TextII.RatCauchy (TextII.constRawSeq a)`

どの二項の差も 0 なので、どんな正の誤差にも開始番号 `N = 0` が使えます。`TextII.constSeq a` はこの証明を数列と組にしたものです。
-/
TheoremDoc TextII.constCauchy as "TextII.constCauchy"

/--
`TextII.seqRelRefl q : TextII.seqRel q q`

`TextII.seqRelRefl q` は同じ列の同じ番号の項を比べます。異なる番号どうしを比較する Cauchy 条件は要りません。
-/
TheoremDoc TextII.seqRelRefl as "TextII.seqRelRefl"

/--
`TextII.seqRelSymm q r : TextII.seqRel q r → TextII.seqRel r q`

`TextII.seqRelSymm q r h` は `abs_sub_comm` で差の順序を交換します。開始番号はそのまま使えます。
-/
TheoremDoc TextII.seqRelSymm as "TextII.seqRelSymm"

/--
`TextII.halfErrorBound a b c ε : |a - b| < ε / 2 → |b - c| < ε / 2 → |a - c| < ε`

`TextII.halfErrorBound a b c ε ha hb` では中間の値 `b` を経由します。三角不等式で二つの誤差を合計します。
-/
TheoremDoc TextII.halfErrorBound as "TextII.halfErrorBound"

/--
`TextII.seqRelTrans q r s : TextII.seqRel q r → TextII.seqRel r s → TextII.seqRel q s`

`TextII.seqRelTrans q r s hqr hrs` は、二つの条件に `ε / 2` を指定し、両方の開始番号以降の項を比較します。
-/
TheoremDoc TextII.seqRelTrans as "TextII.seqRelTrans"

/--
`TextII.seqMkEq q r : TextII.seqRel q r → TextII.mkReal q = TextII.mkReal r`

`TextII.seqMkEq q r h` は差が 0 に近づくという証明 `h` を、二列が表す実数の等式に変えます。
-/
TheoremDoc TextII.seqMkEq as "TextII.seqMkEq"

/--
`TextII.recipSmall ε : 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |TextII.recip n| < ε`

`rcases TextII.recipSmall ε hε with ⟨N, hN⟩` とすると、`hN n hn` で番号 `N` 以降の逆数の絶対値を評価できます。
-/
TheoremDoc TextII.recipSmall as "TextII.recipSmall"

/--
`TextII.nearOneCauchy : TextII.RatCauchy TextII.nearOne`

`TextII.nearOneCauchy` は 1 からの距離を各項で `ε / 2` 未満に抑えた結果です。`TextII.nearOneSeq` を作るときに使います。
-/
TheoremDoc TextII.nearOneCauchy as "TextII.nearOneCauchy"

/--
`TextII.nearOneRel : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq`

`TextII.nearOneRel` は定数列と近似列の差の絶対値が `TextII.recip n` になることを使っています。
-/
TheoremDoc TextII.nearOneRel as "TextII.nearOneRel"

/--
`TextII.nearOneSame : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq`

`rw [TextII.nearOneSame]` で同じ実数 1 を表す列を取り替えられます。各項が等しいとは限りません。
-/
TheoremDoc TextII.nearOneSame as "TextII.nearOneSame"

/--
`TextII.constNotRel q r : q ≠ r → ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r)`

`TextII.constNotRel q r hne h` で異なる定数列の同値性 `h` から矛盾を得ます。誤差には正の距離 `|q - r|` を使えます。
-/
TheoremDoc TextII.constNotRel as "TextII.constNotRel"

/--
`TextII.rationalCutNonempty r : (TextII.rationalCut r).Nonempty`

`TextII.rationalCutNonempty r` は切断の中の元の存在を保証します。端点から 1 を引けば具体例になります。
-/
TheoremDoc TextII.rationalCutNonempty as "TextII.rationalCutNonempty"

/--
`TextII.rationalCutProper r : ∃ x : ℚ, x ∉ TextII.rationalCut r`

`TextII.rationalCutProper r` は外の元を一つ与えます。境界 `r` 自身が候補です。
-/
TheoremDoc TextII.rationalCutProper as "TextII.rationalCutProper"

/--
`TextII.rationalCutDownward r : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r`

`TextII.rationalCutDownward r x hx y hy` は `y < x` と `x < r` をつないで所属を示します。
-/
TheoremDoc TextII.rationalCutDownward as "TextII.rationalCutDownward"

/--
`TextII.rationalCutLarger r : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y`

`TextII.rationalCutLarger r x hx` で `x` より大きい切断の元を得ます。中点を取れば境界にも届きません。
-/
TheoremDoc TextII.rationalCutLarger as "TextII.rationalCutLarger"

/--
`TextII.rationalCutIsCut r : TextII.IsCut (TextII.rationalCut r)`

`TextII.rationalCutIsCut r` で四条件を一度に得ます。例えば `.2.2.2` が最大元を持たないことを表します。
-/
TheoremDoc TextII.rationalCutIsCut as "TextII.rationalCutIsCut"

/--
`TextII.cutTwoLarger : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y`

`TextII.cutTwoLarger x hx` は `TextII.rationalCutLarger` で端点を 2 に固定した場合です。
-/
TheoremDoc TextII.cutTwoLarger as "TextII.cutTwoLarger"

/--
`TextII.closedRayNotCut r : ¬ TextII.IsCut {q : ℚ | q ≤ r}`

`TextII.closedRayNotCut r h` は、`r` 自身を含む半直線が切断だという仮定から矛盾を導きます。端点より大きい元を取れません。
-/
TheoremDoc TextII.closedRayNotCut as "TextII.closedRayNotCut"

/--
`TextII.sqrtCutNonempty : TextII.sqrtCut.Nonempty`

`TextII.sqrtCutNonempty` で最初の条件を満たせます。`0 ≤ 0` だけで 0 の所属が分かります。
-/
TheoremDoc TextII.sqrtCutNonempty as "TextII.sqrtCutNonempty"

/--
`TextII.sqrtCutProper : ∃ x : ℚ, x ∉ TextII.sqrtCut`

`TextII.sqrtCutProper` は外の元の存在です。例えば 2 は `0 < 2` かつ `2 < (2 : ℚ) ^ 2` です。
-/
TheoremDoc TextII.sqrtCutProper as "TextII.sqrtCutProper"

/--
`TextII.sqrtCutDownward : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut`

`TextII.sqrtCutDownward x hx y hy` でより小さい有理数の所属を示します。`y ≤ 0` なら平方の比較は不要です。
-/
TheoremDoc TextII.sqrtCutDownward as "TextII.sqrtCutDownward"

/--
`TextII.sqrtStepDiff q : 0 < q → TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2)`

`rw [TextII.sqrtStepDiff q h]` で増減を分子 `2 - q ^ 2` の符号から判定できます。分母は正です。
-/
TheoremDoc TextII.sqrtStepDiff as "TextII.sqrtStepDiff"

/--
`TextII.sqrtStepSquare q : 0 < q → (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2`

`TextII.sqrtStepSquare q h` の右辺は `q ^ 2 - 2` の正の数倍です。更新前後の平方が境界の同じ側にあると分かります。
-/
TheoremDoc TextII.sqrtStepSquare as "TextII.sqrtStepSquare"

/--
`TextII.sqrtStepLarger q : 0 < q → q ^ 2 < 2 → q < TextII.sqrtStep q`

`TextII.sqrtStepLarger q h hs` で正の元 `q` より大きな候補を得ます。切断への所属は別に調べます。
-/
TheoremDoc TextII.sqrtStepLarger as "TextII.sqrtStepLarger"

/--
`TextII.sqrtStepBelow q : 0 < q → q ^ 2 < 2 → (TextII.sqrtStep q) ^ 2 < 2`

`Or.inr (TextII.sqrtStepBelow q h hs)` で、更新後の値が `TextII.sqrtCut` に属することを示せます。
-/
TheoremDoc TextII.sqrtStepBelow as "TextII.sqrtStepBelow"

/--
`TextII.sqrtCutLarger : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r`

`TextII.sqrtCutLarger q hq` はどの元にも使えます。`q ≤ 0` なら 1、正なら更新式の値を取れます。
-/
TheoremDoc TextII.sqrtCutLarger as "TextII.sqrtCutLarger"

/--
`TextII.sqrtCutIsCut : TextII.IsCut TextII.sqrtCut`

`TextII.sqrtCutIsCut` で四条件がそろいます。`TextII.sqrtCutIsCut.2.2.1` は下方閉性です。
-/
TheoremDoc TextII.sqrtCutIsCut as "TextII.sqrtCutIsCut"

/--
`TextII.sqrtCutUpper s : 0 < s → 2 < s ^ 2 → ∀ x ∈ TextII.sqrtCut, x ≤ s`

`TextII.sqrtCutUpper s hs hsq` は `s ∈ upperBounds TextII.sqrtCut` の証明として使えます。平方が 2 より大きいことに加え、正であることも必要です。
-/
TheoremDoc TextII.sqrtCutUpper as "TextII.sqrtCutUpper"

/--
`TextII.sqrtStepAbove s : 0 < s → 2 < s ^ 2 → 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2`

`rcases TextII.sqrtStepAbove s hs hsq with ⟨hp, hlt, hsq'⟩` で新しい正の候補、狭義の減少、平方が 2 を超えることを同時に得ます。
-/
TheoremDoc TextII.sqrtStepAbove as "TextII.sqrtStepAbove"

/--
`TextII.sqrtCutNoSup : (∀ s : ℚ, s ^ 2 ≠ 2) → ¬ ∃ s : ℚ, IsLUB TextII.sqrtCut s`

`TextII.sqrtCutNoSup hNoSquare` は有理数の範囲での結論です。平方が 2 になる有理数がないことを `hNoSquare` として渡します。
-/
TheoremDoc TextII.sqrtCutNoSup as "TextII.sqrtCutNoSup"

/--
`TextII.natToMyIntInj : Function.Injective TextII.natToMyInt`

`TextII.natToMyIntInj h` で像の等式を自然数の等式に戻せます。第二成分が両方とも 0 です。
-/
TheoremDoc TextII.natToMyIntInj as "TextII.natToMyIntInj"

/--
`TextII.intToMyRatInj : Function.Injective TextII.intToMyRat`

`TextII.intToMyRatInj h` は分母 1 の組の交差積から、分子の等号を取り出します。
-/
TheoremDoc TextII.intToMyRatInj as "TextII.intToMyRatInj"

/--
`TextII.ratToMyRealInj : Function.Injective TextII.ratToMyReal`

`TextII.ratToMyRealInj h` で定数列の類の等号から、もとの有理数の等号が分かります。
-/
TheoremDoc TextII.ratToMyRealInj as "TextII.ratToMyRealInj"

/--
`mul_right_cancel₀ : b ≠ 0 → a * b = c * b → a = c`

`apply mul_right_cancel₀ hb` で等号の両辺に非零の `b` を掛けた等式に帰着します。分母をそろえるときに使えます。
-/
TheoremDoc mul_right_cancel₀ as "mul_right_cancel₀"

/--
`abs_sub_le a b c : |a - c| ≤ |a - b| + |b - c|`

`have ht := abs_sub_le a b c` で中間の値 `b` を経由する三角不等式を得ます。
-/
TheoremDoc abs_sub_le as "abs_sub_le"

/--
`abs_sub_comm a b : |a - b| = |b - a|`

`rw [abs_sub_comm a b]` で絶対値の中の差を逆向きにします。
-/
TheoremDoc abs_sub_comm as "abs_sub_comm"

/--
`div_neg_of_neg_of_pos : a < 0 → 0 < b → a / b < 0`

分子が負、分母が正なら、`div_neg_of_neg_of_pos ha hb` で商が負だと分かります。
-/
TheoremDoc div_neg_of_neg_of_pos as "div_neg_of_neg_of_pos"

/--
`TextII.intRel_iff : TextII.intRel p q ↔ p.1 + q.2 = p.2 + q.1`

`rw [TextII.intRel_iff]` で目標を、`rw [TextII.intRel_iff] at h` で仮定を交差和に直します。
-/
TheoremDoc TextII.intRel_iff as "TextII.intRel_iff"

/--
`TextII.ratRel_iff : TextII.ratRel p q ↔ p.1 * q.2.val = p.2.val * q.1`

`rw [TextII.ratRel_iff]` で代表元の関係を整数の等式に直します。`.2.val` は分母の値です。
-/
TheoremDoc TextII.ratRel_iff as "TextII.ratRel_iff"

/--
`TextII.intMul_balance p p' q : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) ↔ (p.1 + p'.2) * q.1 + (p.2 + p'.1) * q.2 = (p.2 + p'.1) * q.1 + (p.1 + p'.2) * q.2`

`rw [TextII.intMul_balance]` で `q.1` と `q.2` の係数に交差和が現れます。仮定で係数をそろえると両辺が一致します。
-/
TheoremDoc TextII.intMul_balance as "TextII.intMul_balance"

/--
`TextII.mem_sqrtCut : x ∈ TextII.sqrtCut ↔ x ≤ 0 ∨ x ^ 2 < 2`

`rw [TextII.mem_sqrtCut] at hx` として、非正の場合と平方が 2 未満の場合を分けて扱います。
-/
TheoremDoc TextII.mem_sqrtCut as "TextII.mem_sqrtCut"

/--
`linear_combination r * hp + s * hq`

等式 `hp` と `hq` を指定した倍数だけ足し、整理すると目標の等式になることを確認します。左右を反転するだけなら `linear_combination -h` が使えます。
-/
TacticDoc «linear_combination»

/--
`field_simp [hd]`

`hd : q + 2 ≠ 0` を使って分母を払います。残った多項式の等式は `ring` で整理できます。
-/
TacticDoc «field_simp»
