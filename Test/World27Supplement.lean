import Game.Topics.StructureIsomorphisms

open Set

namespace TextII

-- 構造を保存する条件と、その逆写像についての条件を比較する。
example (u v : EvenInt) : evenAddEquiv.symm (u + v) = evenAddEquiv.symm u + evenAddEquiv.symm v := by
  exact evenAddEquiv.symm.map_add u v

-- Equiv と AddEquiv と OrderIso を比較する。
#check shiftEquiv
#check shiftOrderIso
#check evenAddEquiv
#check AddEquiv.refl
#print axioms inversePreservesAdd
#print axioms noMulSurj
#print axioms noMonotoneSurj
#print axioms intEvenAddIso

#print axioms reflectsOrder
#print axioms evenDoubleAdd
#print axioms evenEquiv
#print axioms evenAddEquiv
#print axioms noOrderBijection
#print axioms sameSizeNotOrder

namespace World27

-- 第8問　符号を変える全単射は和を保ち、不等式の向きを逆にします。
def opposite : ℤ ≃ ℤ where
  toFun n := -n
  invFun n := -n
  left_inv := neg_neg
  right_inv := neg_neg

example : PreservesAdd opposite := by
  intro m n
  change -(m + n) = -m + -n
  omega

example (m n : ℤ) : opposite n ≤ opposite m ↔ m ≤ n := by
  change -n ≤ -m ↔ m ≤ n
  omega

example : ¬ Monotone opposite := by
  intro h
  have h01 := h (show (0 : ℤ) ≤ 1 by decide)
  change - (0 : ℤ) ≤ -1 at h01
  omega

example : PreservesAdd (id : ℤ → ℤ) ∧ Monotone (id : ℤ → ℤ) := by
  exact ⟨by intro m n; rfl, monotone_id⟩

-- 第16問　ハッセ図で異なる二元の間の線を確認します。
example : ¬ eqOrder false true ∧ ¬ eqOrder true false := by
  unfold eqOrder
  decide

example : chainOrder false true ∧ ¬ chainOrder true false := by
  unfold chainOrder
  decide

-- 第30問　符号を変えてから 2 倍するともう一つの加法同型になります。
def negativeDouble (n : ℤ) : EvenInt := evenDouble (-n)

example : Function.Bijective negativeDouble ∧ PreservesAdd negativeDouble := by
  constructor
  · exact evenDoubleBijective.comp opposite.bijective
  · intro m n
    apply Subtype.ext
    change 2 * -(m + n) = 2 * -m + 2 * -n
    ring

-- 整数としての値を取り出せば、1 の像だけで写像全体が決まります。
theorem valueAtOne (f : ℤ → EvenInt) (h : PreservesAdd f) (n : ℤ) :
    (f n).val = n * (f 1).val := by
  have add (a b : ℤ) : (f (a + b)).val = (f a).val + (f b).val :=
    congrArg Subtype.val (h a b)
  have zero : (f 0).val = 0 := by
    have h0 := add 0 0
    rw [zero_add] at h0
    omega
  have minusOne : (f (-1)).val = -(f 1).val := by
    have h1 := add (-1) 1
    rw [neg_add_cancel, zero] at h1
    omega
  induction n using Int.induction_on with
  | zero => rw [zero, zero_mul]
  | succ i ih => rw [add, ih, add_mul, one_mul]
  | pred i ih => rw [sub_eq_add_neg, add, ih, minusOne]; ring

-- 全射なら 2 の原像があります。符号はすべての入力で共通です。
theorem classify (f : ℤ → EvenInt) (hs : Function.Surjective f) (h : PreservesAdd f) :
    f = evenDouble ∨ f = negativeDouble := by
  rcases (f 1).property with ⟨k, hk⟩
  rcases hs (evenDouble 1) with ⟨n, hn⟩
  have h2 : (f n).val = 2 * 1 := congrArg Subtype.val hn
  rw [valueAtOne f h n, hk] at h2
  have hu : k * n = 1 := by
    have ht : 2 * (k * n) = 2 * 1 := by
      rw [← h2]
      ring
    omega
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with hpos | hneg
  · left
    funext m
    apply Subtype.ext
    change (f m).val = 2 * m
    rw [valueAtOne f h m, hk, hpos]
    ring
  · right
    funext m
    apply Subtype.ext
    change (f m).val = 2 * -m
    rw [valueAtOne f h m, hk, hneg]
    ring

-- 第35問　可算無限性と「すぐ次の元」の有無を対比します。
example : SameSize ℤ ℚ :=
  sameSizeTrans (sameSizeSymm integersCountablyInfinite) rationalsCountablyInfinite

example : ¬ Nonempty (ℤ ≃o ℚ) := by
  rintro ⟨e⟩
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  obtain ⟨q, hq0, hq1⟩ := exists_between h01
  have lo : (0 : ℤ) < e.symm q := by
    have h := e.symm.strictMono hq0
    rwa [e.symm_apply_apply] at h
  have hi : e.symm q < (1 : ℤ) := by
    have h := e.symm.strictMono hq1
    rwa [e.symm_apply_apply] at h
  omega

end World27
end TextII
