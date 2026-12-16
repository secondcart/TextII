import Game.Topics.CountableSets
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

open Set
open scoped Topology BigOperators

namespace TextII
set_option autoImplicit false

abbrev BitSeq := ℕ → Bool

def zeroSeq : BitSeq := fun _ => false

def alternatingSeq : BitSeq := fun n => decide (n % 2 = 1)

theorem bitsNonempty : Nonempty TextII.BitSeq := by
  exact ⟨TextII.zeroSeq⟩

theorem flipNe (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

def diagonal (f : ℕ → BitSeq) : BitSeq := fun n => !(f n n)

theorem exercise20_3 (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  change (!(f n n)) ≠ f n n
  exact TextII.flipNe (f n n)

theorem diagonalNe (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  intro h
  have hn : TextII.diagonal f n = f n n := congrArg (fun s : TextII.BitSeq => s n) h
  exact TextII.exercise20_3 f n hn

theorem noSurjBitSeq (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.diagonal f) with ⟨n, hn⟩
  exact TextII.diagonalNe f n hn.symm

theorem bitSeqNotCountable : ¬ Countable TextII.BitSeq := by
  intro hc
  letI : Nonempty TextII.BitSeq := TextII.bitsNonempty
  rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩
  exact TextII.noSurjBitSeq f hf

theorem notCountableOfInj {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  intro hb
  letI : Countable β := hb
  exact ha (TextII.countableOfInj f hf)

noncomputable def digit (b : Bool) : ℝ := if b then 1 else 0

theorem digitBounds (b : Bool) : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1 := by
  cases b <;> norm_num [TextII.digit]

noncomputable def weight (n : ℕ) : ℝ := (2 / 3 : ℝ) * (1 / 3 : ℝ)^n

noncomputable def bitTerm (s : BitSeq) (n : ℕ) : ℝ := weight n * digit (s n)

noncomputable def ternary (s : BitSeq) : ℝ := ∑' n : ℕ, bitTerm s n

/- この節の一般的な級数の性質は、ゲーム内では証明済みの補題として使える。 -/
theorem geometricConverges {r : ℝ} (h : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => r ^ n) :=
  summable_geometric_of_lt_one h hr

theorem scaleSeries {a : ℕ → ℝ} (c : ℝ) (h : Summable a) :
    Summable (fun n => c * a n) :=
  h.mul_left c

theorem compareSeries {a b : ℕ → ℝ} (hb : Summable b) (ha : ∀ n, 0 ≤ a n)
    (hab : ∀ n, a n ≤ b n) : Summable a :=
  Summable.of_nonneg_of_le ha hab hb

theorem geometricTotal (c : ℝ) {r : ℝ} (h : 0 ≤ r) (hr : r < 1) :
    (∑' n : ℕ, c * r ^ n) = c * (1 - r)⁻¹ := by
  rw [Summable.tsum_mul_left c (geometricConverges h hr), tsum_geometric_of_lt_one h hr]

theorem boundSeries {a b : ℕ → ℝ} {x : ℝ} (ha : Summable a) (hb : Summable b)
    (hs : (∑' n, b n) = x) (h0 : ∀ n, 0 ≤ a n) (hle : ∀ n, a n ≤ b n) :
    0 ≤ (∑' n, a n) ∧ (∑' n, a n) ≤ x :=
  ⟨tsum_nonneg h0, (ha.tsum_le_tsum hle hb).trans_eq hs⟩

theorem scaleTotal {a b : ℕ → ℝ} {c : ℝ} (hb : Summable b)
    (h : ∀ n, a n = c * b n) : (∑' n, a n) = c * (∑' n, b n) := by
  rw [tsum_congr h, hb.tsum_mul_left c]

theorem firstTerm {a : ℕ → ℝ} (h : Summable a) :
    (∑' n, a n) = a 0 + ∑' n, a (n + 1) := h.tsum_eq_zero_add

theorem geoSummable : Summable (fun n : ℕ => (1 / 3 : ℝ)^n) := by
  apply TextII.geometricConverges
  norm_num
  norm_num

theorem weightSummable : Summable TextII.weight := by
  exact TextII.scaleSeries (2 / 3) TextII.geoSummable

theorem weightNonneg (n : ℕ) : 0 ≤ TextII.weight n := by
  unfold TextII.weight
  positivity

theorem termNonneg (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  apply mul_nonneg
  exact TextII.weightNonneg n
  exact (TextII.digitBounds (s n)).1

theorem termLe (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s n ≤ TextII.weight n := by
  have hd := (TextII.digitBounds (s n)).2
  have hw := TextII.weightNonneg n
  have h := mul_le_mul_of_nonneg_left hd hw
  rw [mul_one] at h
  exact h

theorem termSummable (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  apply TextII.compareSeries TextII.weightSummable
  exact TextII.termNonneg s
  exact TextII.termLe s

theorem weightSum : (∑' n : ℕ, TextII.weight n) = 1 := by
  unfold TextII.weight
  rw [TextII.geometricTotal (2 / 3) (r := 1 / 3) (by norm_num) (by norm_num)]
  norm_num

theorem ternaryBounds (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  apply TextII.boundSeries (TextII.termSummable s) TextII.weightSummable TextII.weightSum
  exact TextII.termNonneg s
  exact TextII.termLe s

def tailSeq (s : BitSeq) : BitSeq := fun n => s (n + 1)

theorem termShift (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]
  ring

theorem tailSum (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  apply TextII.scaleTotal (TextII.termSummable (TextII.tailSeq s))
  exact TextII.termShift s

theorem headTail (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  unfold TextII.ternary
  rw [TextII.firstTerm (TextII.termSummable s)]
  rw [TextII.tailSum s]
  simp [TextII.bitTerm, TextII.weight, TextII.ternary]

theorem codingRange : Set.range TextII.ternary ⊆ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  rcases hy with ⟨s, rfl⟩
  exact TextII.ternaryBounds s

theorem codingOutsideRange : ¬ Function.Surjective TextII.ternary := by
  intro hf
  rcases hf 2 with ⟨s, hs⟩
  have hu := (TextII.ternaryBounds s).2
  linarith

theorem codingThirdPositive : (0 : ℝ) < 1 / 3 := by
  positivity

theorem codingLowerThird (x : ℝ) (hx : x ≤ 1) : (1 / 3 : ℝ) * x ≤ 1 / 3 := by
  linarith

theorem codingUpperThird (y : ℝ) (hy : 0 ≤ y) : 2 / 3 ≤ (2 / 3 : ℝ) + (1 / 3 : ℝ) * y := by
  linarith

theorem codingSeparatedThirds (u v : ℝ) (hu : u ≤ 1 / 3) (hv : 2 / 3 ≤ v) : u < v := by
  have h : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  linarith

theorem codingMissMiddle (u : ℝ) (h : u ≤ 1 / 3 ∨ 2 / 3 ≤ u) : u ≠ 1 / 2 := by
  intro he
  rcases h with hl | hr
  linarith
  linarith

theorem codingCancelPrefix (c x y : ℝ) (h : c + (1 / 3 : ℝ) * x = c + (1 / 3 : ℝ) * y) : x = y := by
  linarith

theorem codingHeadTailExt (a b : TextII.BitSeq) (h : a 0 = b 0) (ht : TextII.tailSeq a = TextII.tailSeq b) : a = b := by
  funext n
  cases n
  exact h
  apply congrFun ht

theorem codingZeroPrefix (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  rw [TextII.headTail s, h]
  norm_num [TextII.digit]

theorem codingOnePrefix (s : TextII.BitSeq) (h : s 0 = true) : TextII.ternary s = (2 / 3 : ℝ) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  rw [TextII.headTail s, h]
  norm_num [TextII.digit]

theorem headZeroUpper (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  rw [TextII.codingZeroPrefix s h]
  apply TextII.codingLowerThird
  exact (TextII.ternaryBounds (TextII.tailSeq s)).2

theorem headOneLower (s : TextII.BitSeq) (h : s 0 = true) : 2 / 3 ≤ TextII.ternary s := by
  rw [TextII.codingOnePrefix s h]
  apply TextII.codingUpperThird
  exact (TextII.ternaryBounds (TextII.tailSeq s)).1

theorem headMixed (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  intro h
  have h₁ := TextII.headZeroUpper a ha
  have h₂ := TextII.headOneLower b hb
  linarith

theorem headEq (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  cases ha : a 0 <;> cases hb : b 0
  rfl
  exact False.elim (TextII.headMixed a b ha hb h)
  exact False.elim (TextII.headMixed b a hb ha h.symm)
  rfl

theorem tailEq (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  have hh := TextII.headEq a b h
  rw [TextII.headTail a, TextII.headTail b, hh] at h
  exact TextII.codingCancelPrefix _ _ _ h

theorem digitEqStep (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  intro a b h
  have ht := TextII.tailEq a b h
  exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht

theorem digitEq (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  revert n
  apply TextII.natInduction
  exact TextII.headEq
  exact TextII.digitEqStep

theorem ternaryInj : Function.Injective TextII.ternary := by
  intro a b h
  funext n
  exact TextII.digitEq n a b h

theorem realsNotCountable : ¬ Countable ℝ := by
  exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable

noncomputable def ternaryInterval (s : BitSeq) : Set.Icc (0 : ℝ) 1 := ⟨ternary s, ternaryBounds s⟩

theorem intervalInj : Function.Injective TextII.ternaryInterval := by
  intro a b h
  have heq : TextII.ternary a = TextII.ternary b := congrArg (fun x : ↥(Set.Icc (0 : ℝ) 1) => x.val) h
  exact TextII.ternaryInj heq

theorem intervalNotCountable : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable

theorem natRealInj : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  intro a b h
  change (a : ℝ) = (b : ℝ) at h
  exact_mod_cast h

theorem natRealStrict : TextII.SizeLT ℕ ℝ := by
  constructor
  exact TextII.sizeLEOfInj (fun n : ℕ => (n : ℝ)) TextII.natRealInj
  intro h
  rcases h with ⟨e⟩
  exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)

def rationalReals : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))

def irrationalReals : Set ℝ := Set.univ \ rationalReals

theorem rationalRealsCountable : TextII.rationalReals.Countable := by
  letI : Countable ℚ := TextII.rationalsCountable
  exact TextII.countableRange (fun q : ℚ => (q : ℝ))

theorem rationalIrrationalUnion : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  apply Set.ext
  intro x
  simp only [TextII.irrationalReals, Set.mem_union, Set.mem_sdiff, Set.mem_univ]
  by_cases h : x ∈ TextII.rationalReals
  simp [h]
  simp [h]

theorem exercise20_4 : ¬ TextII.irrationalReals.Countable := by
  intro h
  have hu := Set.Countable.union TextII.rationalRealsCountable h
  rw [TextII.rationalIrrationalUnion] at hu
  exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)

def bitsToSet (s : BitSeq) : Set ℕ := {n | s n = true}

noncomputable def setToBits (S : Set ℕ) : BitSeq := by
  classical
  exact fun n => decide (n ∈ S)

theorem bitsRoundTrip (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  funext n
  cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]

theorem setRoundTrip (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  apply Set.ext
  intro n
  simp [TextII.bitsToSet, TextII.setToBits]

noncomputable def bitsSetEquiv : BitSeq ≃ Set ℕ where
  toFun := bitsToSet
  invFun := setToBits
  left_inv := bitsRoundTrip
  right_inv := setRoundTrip

theorem diagonalSet (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  apply Set.ext
  intro n
  change (!(f n n)) = true ↔ ¬ f n n = true
  cases f n n <;> decide

end TextII

/-- 自然数を添字とする0–1無限列。false が0、true が1です。 -/
DefinitionDoc TextII.BitSeq as "TextII.BitSeq"
/-- すべての成分が false の列。 -/
DefinitionDoc TextII.zeroSeq as "TextII.zeroSeq"
/-- 偶数添字で0、奇数添字で1を取る列。 -/
DefinitionDoc TextII.alternatingSeq as "TextII.alternatingSeq"
/-- 第n番目の列の第n成分を反転した列。 -/
DefinitionDoc TextII.diagonal as "TextII.diagonal"
/-- Bool の false を実数0、true を実数1に送ります。 -/
DefinitionDoc TextII.digit as "TextII.digit"
/-- 0始まりの第n項の重み。2/3^(n+1) に対応します。 -/
DefinitionDoc TextII.weight as "TextII.weight"
/-- 列の第n成分に重みを掛けた三進級数の項。 -/
DefinitionDoc TextII.bitTerm as "TextII.bitTerm"
/-- 三進級数の無限和。総和可能性は別に証明します。 -/
DefinitionDoc TextII.ternary as "TextII.ternary"
/-- 先頭を除き添字を0から振り直した列。 -/
DefinitionDoc TextII.tailSeq as "TextII.tailSeq"
/-- 三進級数の終域を閉区間に狭めた写像。 -/
DefinitionDoc TextII.ternaryInterval as "TextII.ternaryInterval"
/-- 有理数型から実数型への写像の像。実数内の有理数全体です。 -/
DefinitionDoc TextII.rationalReals as "TextII.rationalReals"
/-- 実数全体から実数内の有理数全体を除いた集合。 -/
DefinitionDoc TextII.irrationalReals as "TextII.irrationalReals"
/-- 成分が true である添字を集めた部分集合。 -/
DefinitionDoc TextII.bitsToSet as "TextII.bitsToSet"
/-- 集合への所属を真偽値に変換した列。任意の集合を扱うため古典論理を利用します。 -/
DefinitionDoc TextII.setToBits as "TextII.setToBits"
/-- 列と自然数の部分集合の間の全単射。両側の逆写像条件は証明済みです。 -/
DefinitionDoc TextII.bitsSetEquiv as "TextII.bitsSetEquiv"
/-- 級数が総和可能であることを表す述語。 -/
DefinitionDoc Summable as "Summable"
/-- 無限和を表す定義。記号 ∑' はその記法です。 -/
DefinitionDoc tsum as "tsum"
/-- 実数 r が0以上1未満なら、r の自然数べきからなる幾何級数は総和可能です。 -/
TheoremDoc summable_geometric_of_lt_one as "summable_geometric_of_lt_one"
/-- 総和可能な級数を定数倍しても総和可能です。 -/
TheoremDoc Summable.mul_left as "Summable.mul_left"
/-- 各項が非負で、総和可能な級数に上から抑えられる級数は総和可能です。 -/
TheoremDoc Summable.of_nonneg_of_le as "Summable.of_nonneg_of_le"
/-- 0以上1未満の公比 r に対する幾何級数の和は (1-r) の逆数です。 -/
TheoremDoc tsum_geometric_of_lt_one as "tsum_geometric_of_lt_one"
/-- 総和可能な級数の各項に掛けた定数を無限和の外へ出します。 -/
TheoremDoc Summable.tsum_mul_left as "Summable.tsum_mul_left"
/-- 各項が非負である級数の無限和は非負です。 -/
TheoremDoc tsum_nonneg as "tsum_nonneg"
/-- 二つの総和可能な級数の項ごとの大小を無限和の大小へ移します。 -/
TheoremDoc Summable.tsum_le_tsum as "Summable.tsum_le_tsum"
/-- 各項の等号から無限和の等号を得ます。 -/
TheoremDoc tsum_congr as "tsum_congr"
/-- 自然数を添字とする総和可能な級数を先頭項と残りの級数に分けます。 -/
TheoremDoc Summable.tsum_eq_zero_add as "Summable.tsum_eq_zero_add"
/-- 非負な数を不等式の両辺に左から掛けても向きは変わりません。 -/
TheoremDoc mul_le_mul_of_nonneg_left as "mul_le_mul_of_nonneg_left"
/-- 右から1を掛けても値は変わりません。 -/
TheoremDoc mul_one as "mul_one"
/-- 後続の自然数べきは、元のべきに底を掛けたものです。 -/
TheoremDoc pow_succ as "pow_succ"
/-- 二つの可算集合の和集合は可算です。 -/
TheoremDoc Set.Countable.union as "Set.Countable.union"
/-- 0–1無限列全体は空でない。 -/
TheoremDoc TextII.bitsNonempty as "TextII.bitsNonempty"
/-- 反転した値は元と異なる。 -/
TheoremDoc TextII.flipNe as "TextII.flipNe"
/-- 対角成分の反転。 -/
TheoremDoc TextII.exercise20_3 as "TextII.exercise20_3"
/-- 対角線で作った列は各列と異なる。 -/
TheoremDoc TextII.diagonalNe as "TextII.diagonalNe"
/-- どの列挙も全射ではない。 -/
TheoremDoc TextII.noSurjBitSeq as "TextII.noSurjBitSeq"
/-- 0–1無限列全体は非可算。 -/
TheoremDoc TextII.bitSeqNotCountable as "TextII.bitSeqNotCountable"
/-- 非可算性は単射の終域に伝わる。 -/
TheoremDoc TextII.notCountableOfInj as "TextII.notCountableOfInj"
/-- 実数に変換した桁の範囲。 -/
TheoremDoc TextII.digitBounds as "TextII.digitBounds"
/-- 幾何級数の収束。 -/
TheoremDoc TextII.geoSummable as "TextII.geoSummable"
/-- 重みの級数も収束する。 -/
TheoremDoc TextII.weightSummable as "TextII.weightSummable"
/-- 重みの非負性。 -/
TheoremDoc TextII.weightNonneg as "TextII.weightNonneg"
/-- 三進級数の各項は非負。 -/
TheoremDoc TextII.termNonneg as "TextII.termNonneg"
/-- 三進級数の各項は重み以下。 -/
TheoremDoc TextII.termLe as "TextII.termLe"
/-- 比較判定法で三進級数の収束を示す。 -/
TheoremDoc TextII.termSummable as "TextII.termSummable"
/-- 重みの無限和は1。 -/
TheoremDoc TextII.weightSum as "TextII.weightSum"
/-- 三進符号の範囲です。すべての桁を 0 にした値は 0 で、すべてを 2 にした値は幾何級数の和 1 です。
どの列の値もこの間に入ります。`.1` で下の評価、`.2` で上の評価を取り出せます。 -/
TheoremDoc TextII.ternaryBounds as "TextII.ternaryBounds"
/-- 添字を一つずらした項。 -/
TheoremDoc TextII.termShift as "TextII.termShift"
/-- 尾部の級数の和。 -/
TheoremDoc TextII.tailSum as "TextII.tailSum"
/-- 三進級数を先頭と尾部に分解する。 -/
TheoremDoc TextII.headTail as "TextII.headTail"
/-- 先頭が0なら値は1/3以下。 -/
TheoremDoc TextII.headZeroUpper as "TextII.headZeroUpper"
/-- 先頭が1なら値は2/3以上。 -/
TheoremDoc TextII.headOneLower as "TextII.headOneLower"
/-- 異なる先頭なら三進級数の値も異なる。 -/
TheoremDoc TextII.headMixed as "TextII.headMixed"
/-- 値が等しければ先頭が等しい。 -/
TheoremDoc TextII.headEq as "TextII.headEq"
/-- 値の一致は尾部でも維持される。 -/
TheoremDoc TextII.tailEq as "TextII.tailEq"
/-- 成分一致の帰納段階。 -/
TheoremDoc TextII.digitEqStep as "TextII.digitEqStep"
/-- 数学的帰納法で全成分の一致を得る。 -/
TheoremDoc TextII.digitEq as "TextII.digitEq"
/-- 三進級数による写像は単射。 -/
TheoremDoc TextII.ternaryInj as "TextII.ternaryInj"
/-- 実数は非可算。 -/
TheoremDoc TextII.realsNotCountable as "TextII.realsNotCountable"
/-- 閉区間への写像も単射。 -/
TheoremDoc TextII.intervalInj as "TextII.intervalInj"
/-- 閉区間 [0,1] は非可算。 -/
TheoremDoc TextII.intervalNotCountable as "TextII.intervalNotCountable"
/-- 自然数から実数への単射。 -/
TheoremDoc TextII.natRealInj as "TextII.natRealInj"
/-- 自然数の濃度は実数の濃度より真に小さい。 -/
TheoremDoc TextII.natRealStrict as "TextII.natRealStrict"
/-- 実数内の有理数全体は可算。 -/
TheoremDoc TextII.rationalRealsCountable as "TextII.rationalRealsCountable"
/-- 有理数と無理数の和は全実数。 -/
TheoremDoc TextII.rationalIrrationalUnion as "TextII.rationalIrrationalUnion"
/-- 無理数は非可算。 -/
TheoremDoc TextII.exercise20_4 as "TextII.exercise20_4"
/-- 列を集合に変換して復元する。 -/
TheoremDoc TextII.bitsRoundTrip as "TextII.bitsRoundTrip"
/-- 集合を列に変換して復元する。 -/
TheoremDoc TextII.setRoundTrip as "TextII.setRoundTrip"
/-- 対角線論法を集合の言葉で表す。 -/
TheoremDoc TextII.diagonalSet as "TextII.diagonalSet"
/-- 式の構造から正値性・非負性・非零性を示すタクティクです。今回は非負な重みを証明します。 -/
TacticDoc «positivity»

/-- 正の数 1/3 を不等式 x ≤ 1 の両辺に掛ければ x/3 ≤ 1/3 です。この評価には x が非負という条件さえ不要です。 -/
TheoremDoc TextII.codingLowerThird as "TextII.codingLowerThird"

/-- y が非負なので y/3 も非負です。これを 2/3 に加えても値は小さくなりません。右の区間の左端は 2/3 です。 -/
TheoremDoc TextII.codingUpperThird as "TextII.codingUpperThird"

/-- 両辺から c を引くと x/3 = y/3 です。両辺を 3 倍すれば x = y です。後で c を先頭の桁の寄与、x と y を尾部の値としてこの結果を使います。 -/
TheoremDoc TextII.codingCancelPrefix as "TextII.codingCancelPrefix"

/-- 最初の桁は 0 なので先頭の寄与が消えます。残りの桁は尾部の列を一桁右にずらしたものです。したがって全体の値は尾部の値のちょうど 1/3 です。 -/
TheoremDoc TextII.codingZeroPrefix as "TextII.codingZeroPrefix"

/-- 先頭は (2/3) × 1 なので 2/3 です。尾部の桁は一つ右に移るので寄与は尾部の値の 1/3 です。この二つを足すと求める式になります。 -/
TheoremDoc TextII.codingOnePrefix as "TextII.codingOnePrefix"

/-- 公比が 0 以上 1 未満なら、その自然数乗からなる等比級数は収束します。 -/
TheoremDoc TextII.geometricConverges as "TextII.geometricConverges"

/-- 収束する実数の級数を定数倍しても収束します。 -/
TheoremDoc TextII.scaleSeries as "TextII.scaleSeries"

/-- 非負な各項が、収束する級数の対応する項以下なら、元の級数も収束します。 -/
TheoremDoc TextII.compareSeries as "TextII.compareSeries"

/-- 初項 c、公比 r の等比級数の和は、0 ≤ r < 1 のとき c/(1−r) です。 -/
TheoremDoc TextII.geometricTotal as "TextII.geometricTotal"

/-- 非負の項を一つずつ比較すれば、和も 0 以上で比較先の和以下です。 -/
TheoremDoc TextII.boundSeries as "TextII.boundSeries"

/-- 各項が別の収束級数の各項の c 倍なら、和も c 倍です。 -/
TheoremDoc TextII.scaleTotal as "TextII.scaleTotal"

/-- 収束する級数の第 0 項を外し、残りを添字 0 から数え直します。 -/
TheoremDoc TextII.firstTerm as "TextII.firstTerm"
