import Game.Topics.NumberConstruction

open Set

namespace TextII

-- 通常の Lean ファイルでは calc も使える。数学的な消去則との対応。
theorem intRelTransCalc (p q r : IntPair) (hpq : intRel p q) (hqr : intRel q r) : intRel p r := by
  change p.1 + q.2 = p.2 + q.1 at hpq
  change q.1 + r.2 = q.2 + r.1 at hqr
  change p.1 + r.2 = p.2 + r.1
  have h : (p.1 + r.2) + q.2 = (p.2 + r.1) + q.2 := by
    calc
      (p.1 + r.2) + q.2 = (p.1 + q.2) + r.2 := by ring
      _ = (p.2 + q.1) + r.2 := by rw [hpq]
      _ = p.2 + (q.1 + r.2) := by ring
      _ = p.2 + (q.2 + r.1) := by rw [hqr]
      _ = (p.2 + r.1) + q.2 := by ring
  exact Nat.add_right_cancel h

-- 上限の不存在は、有理数に平方が2の元がないという条件を仮定する。
example (h : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB sqrtCut s :=
  sqrtCutNoSup h

#print axioms intMulRespect
#print axioms ratRelTrans
#print axioms seqRelTrans
#print axioms sqrtCutIsCut
#print axioms sqrtCutNoSup

end TextII

namespace TextII.World26Supplement

/-! ## 第8問　交差和を整数の引き算で読む -/

theorem crossSumIffDifference (a b c d : ℕ) :
    intRel (a, b) (c, d) ↔ (a : ℤ) - b = (c : ℤ) - d := by
  change a + d = b + c ↔ (a : ℤ) - b = (c : ℤ) - d
  omega

example (k : ℕ) : mkInt (k, k + 3) = mkInt (0, 3) := by
  apply intMkEqOfRel
  change k + 3 = (k + 3) + 0
  omega

example (k : ℕ) : mkInt (k + 2, k) = mkInt (2, 0) := by
  apply intMkEqOfRel
  change k + 2 + 0 = k + 2
  omega

/-! ## 第25問　中間の分母を消せる条件 -/

theorem throughZero (p r : ℤ × ℤ) : rawRatRel p (0, 0) ∧ rawRatRel (0, 0) r := by
  simp [rawRatRel]

-- 推移性のこの一歩には、中間の分母 d が非零であれば十分です。
theorem cancelMiddle (a b c d e f : ℤ) (hd : d ≠ 0)
    (h₁ : a * d = b * c) (h₂ : c * f = d * e) : a * f = b * e := by
  apply mul_right_cancel₀ hd
  linear_combination f * h₁ + b * h₂

/-! ## 第34問　証明を組にする順序 -/

-- 完成した組の射影をそのまま渡す旧解答が通らないことを確認します。
example (a : ℚ) : RatCauchy (constRawSeq a) := by
  fail_if_success exact (constSeq a).2
  fail_if_success exact (constSeq a).property
  exact constCauchy a

example (a : ℚ) : constSeq a = (⟨constRawSeq a, constCauchy a⟩ : CauchySeq) := by
  unfold constSeq
  rfl

/-! ## 第44問　1 に下から近づく列 -/

def fromBelow (n : ℕ) : ℚ := 1 - recip n

theorem fromBelowCauchy : RatCauchy fromBelow := by
  intro ε hε
  rcases nearOneCauchy ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro m n hm hn
  -- 1 を中心に折り返すと、項の差の向きが入れ替わります。
  have h : fromBelow m - fromBelow n = nearOne n - nearOne m := by
    unfold fromBelow nearOne
    ring
  rw [h]
  exact hN n m hn hm

def belowSeq : CauchySeq := ⟨fromBelow, fromBelowCauchy⟩

theorem belowSame : mkReal belowSeq = mkReal (constSeq 1) := by
  apply seqMkEq
  intro ε hε
  rcases recipSmall ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  unfold constSeq
  change |1 - recip n - 1| < ε
  rw [show 1 - recip n - 1 = -recip n by ring, abs_neg]
  exact hN n hn

/-! ## 第63問　更新を繰り返した列と切断の上界 -/

def approx : ℕ → ℚ
  | 0 => 1
  | n + 1 => sqrtStep (approx n)

example : approx 1 = 4 / 3 ∧ approx 2 = 7 / 5 := by
  norm_num [approx, sqrtStep]

theorem inside (n : ℕ) : 0 < approx n ∧ (approx n) ^ 2 < 2 := by
  induction n with
  | zero => norm_num [approx]
  | succ n ih =>
    exact ⟨lt_trans ih.1 (sqrtStepLarger _ ih.1 ih.2), sqrtStepBelow _ ih.1 ih.2⟩

theorem rises (n : ℕ) : approx n < approx (n + 1) :=
  sqrtStepLarger _ (inside n).1 (inside n).2

theorem inCut : range approx ⊆ sqrtCut := by
  rintro _ ⟨n, rfl⟩
  exact Or.inr (inside n).2

-- もし全項が s 以下で s² < 2 なら、増分には正の下限があります。
theorem incrementBound (s : ℚ) (hs : 0 < s) (hsq : s ^ 2 < 2)
    (n : ℕ) (hn : approx n ≤ s) :
    (2 - s ^ 2) / (s + 2) ≤ approx (n + 1) - approx n := by
  have hp := (inside n).1
  have hsqr : approx n ^ 2 ≤ s ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hs.le hp.le)]
  rw [approx, sqrtStepDiff _ hp]
  exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

theorem upperBoundsAgree (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) :
    upperBounds (range approx) = upperBounds sqrtCut := by
  ext s
  constructor
  · intro h
    have hb (n : ℕ) : approx n ≤ s := h (mem_range_self n)
    have h1 : 1 ≤ s := hb 0
    have hs : 0 < s := by linarith
    by_cases hlt : s ^ 2 < 2
    · let δ := (2 - s ^ 2) / (s + 2)
      have hd : 0 < δ := div_pos (by linarith) (by linarith)
      have hlow (n : ℕ) : 1 + (n : ℚ) * δ ≤ approx n := by
        induction n with
        | zero => norm_num [approx]
        | succ n ih =>
          push_cast
          have step : δ ≤ approx (n + 1) - approx n := incrementBound s hs hlt n (hb n)
          linarith
      obtain ⟨n, hn⟩ := exists_nat_gt ((s - 1) / δ)
      have hbig := (div_lt_iff₀ hd).mp hn
      exact False.elim (by linarith [hlow n, hb n])
    · exact sqrtCutUpper s hs (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hNoSquare s)))
  · intro h x hx
    exact h (inCut hx)

-- どの有理数の上界も、さらに小さい上界で置き換えられます。
theorem noLeastUpper (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2)
    (s : ℚ) (hs : s ∈ upperBounds (range approx)) :
    ∃ t ∈ upperBounds (range approx), t < s := by
  have h1 : 1 ≤ s := hs (mem_range_self 0)
  have hp : 0 < s := by linarith
  rw [upperBoundsAgree hNoSquare] at hs ⊢
  have hgt : 2 < s ^ 2 := by
    apply lt_of_le_of_ne _ (Ne.symm (hNoSquare s))
    apply le_of_not_gt
    intro hlt
    have hin : sqrtStep s ∈ sqrtCut := Or.inr (sqrtStepBelow s hp hlt)
    exact (not_lt_of_ge (hs hin)) (sqrtStepLarger s hp hlt)
  obtain ⟨ht, hlt, hsq⟩ := sqrtStepAbove s hp hgt
  exact ⟨sqrtStep s, sqrtCutUpper _ ht hsq, hlt⟩

theorem approxNoSup (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) :
    ¬ ∃ s : ℚ, IsLUB (range approx) s := by
  rintro ⟨s, hs⟩
  obtain ⟨t, ht, hlt⟩ := noLeastUpper hNoSquare s hs.1
  exact (not_lt_of_ge (hs.2 ht)) hlt

theorem cutNoSupViaSeq (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) :
    ¬ ∃ s : ℚ, IsLUB sqrtCut s := by
  rintro ⟨s, hs⟩
  apply approxNoSup hNoSquare
  refine ⟨s, ?_⟩
  change IsLeast (upperBounds (range approx)) s
  rw [upperBoundsAgree hNoSquare]
  exact hs

#print axioms TextII.intAdd
#print axioms TextII.ratAdd
#print axioms TextII.seqMkEq
#print axioms TextII.ratToMyRealInj
#print axioms cutNoSupViaSeq

end TextII.World26Supplement
