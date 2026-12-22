import Game.Topics.CardinalityBijections

/-! 第18回の紙の課題を Lean で確かめます。 -/
open Set
set_option autoImplicit false
namespace TextII.World18Supplement

-- 第26問。g が恒等写像なら、どの段階にも元がありません。
theorem noStage {α : Type*} (f : α → α) (n : ℕ) (a : α) :
    a ∉ sbStage f id n := by
  induction n generalizing a with
  | zero =>
    intro ha
    exact ha ⟨a, rfl⟩
  | succ n ih =>
    rintro ⟨x, hx, _⟩
    exact ih x hx

theorem mapWithId {α : Type*} (f : α → α) (a : α) : sbMap f id a = a := by
  apply sbOutside f id a
  intro ha
  rcases (sbStarMem f id a).mp ha with ⟨n, hn⟩
  exact noStage f n a hn

example (a : Fin 3) : sbMap id id a = a := mapWithId id a
example (n : ℕ) : sbMap (fun k => k + 2) id n = n := mapWithId _ n

-- 第26問の三つ目の例。二つの写像の合成で各段階の数は 3 ずつ増えます。
def step1 (n : ℕ) := n + 1
def step2 (n : ℕ) := n + 2

theorem cycleStage (n a : ℕ) :
    a ∈ sbStage step1 step2 n ↔ a = 3 * n ∨ a = 3 * n + 1 := by
  induction n generalizing a with
  | zero =>
    change (¬ ∃ b : ℕ, b + 2 = a) ↔ _
    constructor
    · intro ha
      by_cases h : a < 2
      · omega
      · exfalso
        apply ha
        exact ⟨a - 2, by omega⟩
    · rintro ha ⟨b, hb⟩
      omega
  | succ n ih =>
    constructor
    · rintro ⟨x, hx, he⟩
      have h := (ih x).mp hx
      change x + 1 + 2 = a at he
      omega
    · intro ha
      refine ⟨a - 3, (ih _).mpr (by omega), ?_⟩
      change a - 3 + 1 + 2 = a
      omega

-- 余りが 0, 1 のときは内側、2 のときだけ外側の規則を使います。
theorem cycleValues (k : ℕ) :
    sbMap step1 step2 (3*k) = 3*k + 1 ∧
    sbMap step1 step2 (3*k + 1) = 3*k + 2 ∧
    sbMap step1 step2 (3*k + 2) = 3*k := by
  refine ⟨sbInside step1 step2 _ ?_, sbInside step1 step2 _ ?_, ?_⟩
  · exact (sbStarMem _ _ _).mpr ⟨k, (cycleStage _ _).mpr (Or.inl rfl)⟩
  · exact (sbStarMem _ _ _).mpr ⟨k, (cycleStage _ _).mpr (Or.inr rfl)⟩
  · have hout : 3*k + 2 ∉ sbStar step1 step2 := by
      intro h
      rcases (sbStarMem _ _ _).mp h with ⟨n, hn⟩
      have := (cycleStage n _).mp hn
      omega
    have he := sbOutside step1 step2 _ hout
    change sbMap step1 step2 (3*k + 2) + 2 = 3*k + 2 at he
    omega

-- 第29問。通常の Lean では帰納法を直接書くこともできます。
example (n : ℕ) : sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  induction n with
  | zero => exact succStageZero
  | succ n ih => exact succStageStep n ih

-- 第36問。第 n 段階の開区間を、両端を 2^n 倍した形で表します。
theorem intervalStage (n : ℕ) (x : HalfInterval) :
    x ∈ sbStage halfToClosed closedToHalf n ↔
      1 / 2 < 2 ^ n * x.val ∧ 2 ^ n * x.val < 1 := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, one_mul]
    constructor
    · intro hx
      refine ⟨?_, x.property.2⟩
      by_contra hn
      have h0 : 0 ≤ x.val := x.property.1
      let y : ClosedInterval := ⟨2 * x.val, by constructor <;> linarith⟩
      apply hx
      refine ⟨y, ?_⟩
      apply Subtype.ext
      change 2 * x.val / 2 = x.val
      ring
    · rintro ⟨hx, _⟩ ⟨y, hy⟩
      have he := congrArg Subtype.val hy
      change y.val / 2 = x.val at he
      linarith [y.property.2]
  | succ n ih =>
    rw [pow_succ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change 1 / 2 < 2 ^ n * 2 * (y.val / 2) ∧ 2 ^ n * 2 * (y.val / 2) < 1
      rw [show (2 : ℝ) ^ n * 2 * (y.val / 2) = 2 ^ n * y.val by ring]
      exact (ih y).mp hy
    · rintro ⟨hl, hu⟩
      have h0 : 0 ≤ x.val := x.property.1
      have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hle := mul_le_mul_of_nonneg_right hpow h0
      let y : HalfInterval := ⟨2 * x.val, by constructor <;> linarith⟩
      refine ⟨y, (ih y).mpr ?_, ?_⟩
      · change 1 / 2 < 2 ^ n * (2 * x.val) ∧ 2 ^ n * (2 * x.val) < 1
        rw [← mul_assoc]
        exact ⟨hl, hu⟩
      · apply Subtype.ext
        change 2 * x.val / 2 = x.val
        ring

theorem intervalOutside (x : HalfInterval) (hx : x ∉ sbStar halfToClosed closedToHalf) :
    (sbMap halfToClosed closedToHalf x).val = 2 * x.val := by
  have h := congrArg Subtype.val (sbOutside halfToClosed closedToHalf x hx)
  change (sbMap halfToClosed closedToHalf x).val / 2 = x.val at h
  linarith

example (x : HalfInterval) (hx : x.val = 0) : (sbMap halfToClosed closedToHalf x).val = 0 := by
  have ho : x ∉ sbStar halfToClosed closedToHalf := by
    intro h
    rcases (sbStarMem _ _ _).mp h with ⟨n, hn⟩
    have hl := ((intervalStage n x).mp hn).1
    rw [hx, mul_zero] at hl
    norm_num at hl
  rw [intervalOutside x ho, hx, mul_zero]

-- 開区間の内部は動きません。第 n 段階の不等式だけで確かめられます。
theorem intervalInside (n : ℕ) (x : HalfInterval)
    (hl : 1 / 2 < 2 ^ n * x.val) (hu : 2 ^ n * x.val < 1) :
    (sbMap halfToClosed closedToHalf x).val = x.val := by
  have hx := (intervalStage n x).mpr ⟨hl, hu⟩
  rw [sbInside halfToClosed closedToHalf x ((sbStarMem _ _ _).mpr ⟨n, hx⟩)]
  rfl

-- 2^k x = 1 となる境界点はどの開区間にも入りません。
-- n < k なら第 n 段階の左端以下、k ≤ n なら右端以上です。
theorem intervalBoundary (k : ℕ) (x : HalfInterval) (hk : 2 ^ k * x.val = 1) :
    (sbMap halfToClosed closedToHalf x).val = 2 * x.val := by
  apply intervalOutside
  intro h
  rcases (sbStarMem _ _ _).mp h with ⟨n, hn⟩
  rcases (intervalStage n x).mp hn with ⟨hl, hu⟩
  have h0 : 0 ≤ x.val := x.property.1
  rcases lt_or_ge n k with hnk | hkn
  · have hpow : (2 : ℝ) ^ (n + 1) ≤ 2 ^ k :=
      pow_le_pow_right₀ (by norm_num) hnk
    rw [pow_succ] at hpow
    linarith [mul_le_mul_of_nonneg_right hpow h0]
  · have hpow : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hkn
    linarith [mul_le_mul_of_nonneg_right hpow h0]

example (x : HalfInterval) (hx : x.val = 1 / 2) : (sbMap halfToClosed closedToHalf x).val = 1 := by
  rw [intervalBoundary 1 x (by rw [hx]; norm_num), hx]
  norm_num

example (x : HalfInterval) (hx : x.val = 1 / 8) : (sbMap halfToClosed closedToHalf x).val = 1 / 4 := by
  rw [intervalBoundary 3 x (by rw [hx]; norm_num), hx]
  norm_num

example (x : HalfInterval) (hx : x.val = 3 / 8) : (sbMap halfToClosed closedToHalf x).val = 3 / 8 := by
  rw [intervalInside 1 x (by rw [hx]; norm_num) (by rw [hx]; norm_num), hx]


example (x : HalfInterval) (hx : x.val = 1 / 4) : (sbMap halfToClosed closedToHalf x).val = 1 / 2 := by
  rw [intervalBoundary 2 x (by rw [hx]; norm_num), hx]
  norm_num

example (x : HalfInterval) (hx : x.val = 3 / 4) : (sbMap halfToClosed closedToHalf x).val = 3 / 4 := by
  rw [intervalInside 0 x (by rw [hx]; norm_num) (by rw [hx]; norm_num), hx]

-- 第53問。指定された並びで、両方向を式で与えます。
def enumerateInt (n : PosNat) : ℤ :=
  if n.val % 2 = 0 then (n.val : ℤ) / 2 else -((n.val : ℤ) / 2)

def direct : PosNat ≃ ℤ where
  toFun := enumerateInt
  invFun z := intToPos (-z)
  left_inv := by
    intro n
    apply posToIntInj
    change ((intToPos (-enumerateInt n)).val : ℤ) = n.val
    rw [intToPosCast]
    have hn : 0 < n.val := n.property
    unfold enumerateInt intCode
    split_ifs <;> omega
  right_inv := by
    intro z
    change enumerateInt (intToPos (-z)) = z
    have he := intToPosCast (-z)
    unfold intCode at he
    unfold enumerateInt
    split_ifs at * <;> omega

#eval [direct ⟨1, by decide⟩, direct ⟨2, by decide⟩, direct ⟨3, by decide⟩,
       direct ⟨4, by decide⟩, direct ⟨5, by decide⟩]
#eval [intCode (-3), intCode 0, intCode 3]

-- この実装がどの公理に依存しているかを調べます。
#print axioms Equiv.ofBijective
#print axioms Fintype.equivFin
#print axioms TextII.sbStarClosed
#print axioms TextII.sbOutsideRange
#print axioms TextII.sbMap
#print axioms TextII.sbOutside
#print axioms TextII.sbInjective
#print axioms TextII.sbSurjective
#print axioms TextII.schroederBernstein
#print axioms TextII.succStageZero
#print axioms TextII.intCodeInj
#print axioms TextII.posNatSameSizeInt
#print axioms direct

end TextII.World18Supplement
