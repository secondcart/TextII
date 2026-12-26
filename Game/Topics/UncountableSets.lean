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

theorem diagonalEntryNe (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  change (!(f n n)) ≠ f n n
  exact TextII.flipNe (f n n)

theorem diagonalNe (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  intro h
  have hn : TextII.diagonal f n = f n n := congrFun h n
  exact TextII.diagonalEntryNe f n hn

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
  have heq : TextII.ternary a = TextII.ternary b := congrArg Subtype.val h
  exact TextII.ternaryInj heq

theorem intervalNotCountable : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable

theorem natRealInj : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  intro a b h
  change (a : ℝ) = (b : ℝ) at h
  exact_mod_cast h

theorem natRealStrict : TextII.SizeLT ℕ ℝ := by
  constructor
  exact TextII.sizeLEOfInj (Nat.cast : ℕ → ℝ) TextII.natRealInj
  intro h
  rcases h with ⟨e⟩
  exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)

def rationalReals : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))

def irrationalReals : Set ℝ := Set.univ \ rationalReals

theorem rationalRealsCountable : TextII.rationalReals.Countable := by
  letI : Countable ℚ := TextII.rationalsCountable
  apply TextII.countableRange

theorem rationalIrrationalUnion : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  ext x
  simp only [TextII.irrationalReals, Set.mem_union, Set.mem_sdiff, Set.mem_univ]
  by_cases h : x ∈ TextII.rationalReals
  simp [h]
  simp [h]

theorem irrationalRealsNotCountable : ¬ TextII.irrationalReals.Countable := by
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
  ext n
  simp [TextII.bitsToSet, TextII.setToBits]

noncomputable def bitsSetEquiv : BitSeq ≃ Set ℕ where
  toFun := bitsToSet
  invFun := setToBits
  left_inv := bitsRoundTrip
  right_inv := setRoundTrip

theorem diagonalSet (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  ext n
  change (!(f n n)) = true ↔ ¬ f n n = true
  cases f n n <;> decide

end TextII

/--
`TextII.BitSeq = (ℕ → Bool)`

`s : TextII.BitSeq` の第 n 成分は `s n` です。添字は 0 から始まり、`false` を 0、`true` を 1 と読みます。
-/
DefinitionDoc TextII.BitSeq as "TextII.BitSeq"

/--
`TextII.zeroSeq n = false`

すべての成分が 0 の列です。`⟨TextII.zeroSeq⟩` は `Nonempty TextII.BitSeq` の証人を指定します。
-/
DefinitionDoc TextII.zeroSeq as "TextII.zeroSeq"

/--
`TextII.alternatingSeq n = decide (n % 2 = 1)`

添字が奇数かどうかを `decide` で真偽値に変えます。先頭の `TextII.alternatingSeq 0` は `false` なので、列は 0, 1, 0, 1, … と続きます。
-/
DefinitionDoc TextII.alternatingSeq as "TextII.alternatingSeq"

/--
`TextII.diagonal f n = !(f n n)`

`f : ℕ → TextII.BitSeq` の第 n 行の第 n 成分だけを `!` で反転します。`TextII.diagonal f` は反転後の列全体です。
-/
DefinitionDoc TextII.diagonal as "TextII.diagonal"

/--
`TextII.digit b = if b then (1 : ℝ) else 0`

`TextII.digit true` は 1 です。三進展開の桁に当たるのはその 2 倍で、`false` なら 0、`true` なら 2 です。
-/
DefinitionDoc TextII.digit as "TextII.digit"

/--
`TextII.weight n = (2 / 3 : ℝ) * (1 / 3) ^ n`

`TextII.weight 0` は 2/3 です。`unfold TextII.weight` で、次の重みが直前の 1/3 になる理由を公比から読めます。
-/
DefinitionDoc TextII.weight as "TextII.weight"

/--
`TextII.bitTerm s n = TextII.weight n * TextII.digit (s n)`

`s n = false` ならこの項は 0、`s n = true` なら重み全体です。`mul_nonneg` を使えば因子ごとに符号を調べられます。
-/
DefinitionDoc TextII.bitTerm as "TextII.bitTerm"

/--
`TextII.ternary s = ∑' n : ℕ, TextII.bitTerm s n`

二値列を実数に移す三進級数の和です。`unfold TextII.ternary` で和を表示し、`TextII.firstTerm` で先頭を取り出せます。
-/
DefinitionDoc TextII.ternary as "TextII.ternary"

/--
`TextII.tailSeq s n = s (n + 1)`

先頭を除いて添字を振り直します。`TextII.tailSeq s 0` と `s 1` は定義から一致します。
-/
DefinitionDoc TextII.tailSeq as "TextII.tailSeq"

/--
`TextII.ternaryInterval s = ⟨TextII.ternary s, TextII.ternaryBounds s⟩`

値と `0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1` の証明を組にして閉区間の元にします。`congrArg Subtype.val h` で値の等号を取り出せます。
-/
DefinitionDoc TextII.ternaryInterval as "TextII.ternaryInterval"

/--
`TextII.rationalReals = Set.range (fun q : ℚ => (q : ℝ))`

`x ∈ TextII.rationalReals` なら、`x` と実数として等しい有理数が存在します。実数への埋め込みの像なので `TextII.countableRange` が使えます。
-/
DefinitionDoc TextII.rationalReals as "TextII.rationalReals"

/--
`TextII.irrationalReals = Set.univ \ TextII.rationalReals`

実数全体から有理数を除いた集合です。`Set.mem_sdiff` で所属条件を開くと、重要なのは `x ∉ TextII.rationalReals` です。
-/
DefinitionDoc TextII.irrationalReals as "TextII.irrationalReals"

/--
`TextII.bitsToSet s = {n | s n = true}`

`n ∈ TextII.bitsToSet s` は `s n = true` と同じ条件です。列の各成分を集合への所属として読み替えられます。
-/
DefinitionDoc TextII.bitsToSet as "TextII.bitsToSet"

/--
`TextII.setToBits S n = decide (n ∈ S)`

任意の `S : Set ℕ` について、所属を古典論理で判定して `Bool` に移します。`simp [TextII.setToBits]` で所属条件に戻せます。一般に計算法が得られるとは限りません。
-/
DefinitionDoc TextII.setToBits as "TextII.setToBits"

/--
`TextII.bitsSetEquiv : TextII.BitSeq ≃ Set ℕ`

順方向は `TextII.bitsToSet`、逆方向は `TextII.setToBits` です。`TextII.bitsSetEquiv.injective` は列から集合への単射性を与えます。
-/
DefinitionDoc TextII.bitsSetEquiv as "TextII.bitsSetEquiv"

/--
`Summable a ↔ ∃ x : ℝ, HasSum a x`

`a : ℕ → ℝ` について、各項を足した和が存在するという条件です。ここでは非負の級数を扱います。`Summable a` を確かめてから和を分けたり比較したりします。
-/
DefinitionDoc Summable as "Summable"

/--
`tsum a = ∑' n : ℕ, a n`

`a : ℕ → ℝ` の無限和の記法です。総和可能でないときも `tsum a` という式は書けるため、収束の根拠には `Summable a` が必要です。
-/
DefinitionDoc tsum as "tsum"

/--
`summable_geometric_of_lt_one : 0 ≤ r → r < 1 → Summable (fun n : ℕ => r ^ n)`

実数の公比 `r` に対し、`summable_geometric_of_lt_one h0 h1` が等比級数の収束を与えます。教材の `TextII.geometricConverges` はこの定理を使います。
-/
TheoremDoc summable_geometric_of_lt_one as "summable_geometric_of_lt_one"

/--
`Summable.mul_left c : Summable a → Summable (fun n => c * a n)`

`ha : Summable a` に対し `ha.mul_left c` で定数倍しても総和可能だと分かります。`TextII.scaleSeries` でも同じ操作ができます。
-/
TheoremDoc Summable.mul_left as "Summable.mul_left"

/--
`Summable.of_nonneg_of_le : (∀ n, 0 ≤ a n) → (∀ n, a n ≤ b n) → Summable b → Summable a`

`Summable.of_nonneg_of_le h0 hle hb` で、比較先 b の収束を a に移します。`TextII.compareSeries` では `hb` を先に渡します。
-/
TheoremDoc Summable.of_nonneg_of_le as "Summable.of_nonneg_of_le"

/--
`tsum_geometric_of_lt_one : 0 ≤ r → r < 1 → (∑' n : ℕ, r ^ n) = (1 - r)⁻¹`

初項が 1 の等比級数です。`rw [tsum_geometric_of_lt_one h0 h1]` で和を計算式に置き換えます。初項が c の場合は `TextII.geometricTotal` が使えます。
-/
TheoremDoc tsum_geometric_of_lt_one as "tsum_geometric_of_lt_one"

/--
`Summable.tsum_mul_left c : Summable a → (∑' n, c * a n) = c * (∑' n, a n)`

`ha : Summable a` があれば `rw [ha.tsum_mul_left c]` で、各項に共通の係数を和の外へ出せます。
-/
TheoremDoc Summable.tsum_mul_left as "Summable.tsum_mul_left"

/--
`tsum_nonneg : (∀ n, 0 ≤ a n) → 0 ≤ ∑' n, a n`

各項が非負である証明 `h0` から `tsum_nonneg h0` で和の下界を得ます。この不等式だけから収束は結論できません。
-/
TheoremDoc tsum_nonneg as "tsum_nonneg"

/--
`Summable.tsum_le_tsum : (∀ n, a n ≤ b n) → Summable a → Summable b → (∑' n, a n) ≤ ∑' n, b n`

`ha : Summable a`、`hb : Summable b` なら、項ごとの比較 `hle` を使い `ha.tsum_le_tsum hle hb` と書けます。
-/
TheoremDoc Summable.tsum_le_tsum as "Summable.tsum_le_tsum"

/--
`tsum_congr : (∀ n, a n = b n) → (∑' n, a n) = ∑' n, b n`

`h : ∀ n, a n = b n` から `tsum_congr h` で和を書き換えます。`TextII.scaleTotal` では、係数を外に出す前に各項をそろえます。
-/
TheoremDoc tsum_congr as "tsum_congr"

/--
`Summable.tsum_eq_zero_add : Summable a → (∑' n, a n) = a 0 + ∑' n, a (n + 1)`

`ha.tsum_eq_zero_add` で先頭の一項を取り出します。残りの和でも添字は 0 から始まるため、項の番号を 1 だけ進めます。
-/
TheoremDoc Summable.tsum_eq_zero_add as "Summable.tsum_eq_zero_add"

/--
`mul_le_mul_of_nonneg_left : b ≤ c → 0 ≤ a → a * b ≤ a * c`

`mul_le_mul_of_nonneg_left hbc ha` は両辺の左から非負な a を掛けます。a が 0 の場合も含みます。
-/
TheoremDoc mul_le_mul_of_nonneg_left as "mul_le_mul_of_nonneg_left"

/--
`mul_one a : a * 1 = a`

`rw [mul_one] at h` で `h` の右辺などにある 1 との積を簡単にします。左から 1 を掛けた式とは順序が異なります。
-/
TheoremDoc mul_one as "mul_one"

/--
`pow_succ a n : a ^ (n + 1) = a ^ n * a`

`rw [pow_succ]` は底を一つ取り出します。底が `1 / 3` なら、添字を 1 増やしたときの重みの変化が見えます。
-/
TheoremDoc pow_succ as "pow_succ"

/--
`Set.Countable.union : S.Countable → T.Countable → (S ∪ T).Countable`

`Set.Countable.union hS hT` で二つの可算集合の和集合を扱います。両者が交わっていても使えます。
-/
TheoremDoc Set.Countable.union as "Set.Countable.union"

/--
`TextII.bitsNonempty : Nonempty TextII.BitSeq`

`TextII.zeroSeq` が一本あるので、可算性を列挙の存在に読み替えるときの非空条件を満たします。
-/
TheoremDoc TextII.bitsNonempty as "TextII.bitsNonempty"

/--
`TextII.flipNe b : (!b) ≠ b`

`TextII.flipNe (f n n)` は、表の対角成分を反転した値が元の値と異なることを示します。
-/
TheoremDoc TextII.flipNe as "TextII.flipNe"

/--
`TextII.diagonalEntryNe f n : TextII.diagonal f n ≠ f n n`

第 n 行と対角列の第 n 成分が等しいという仮定 `h` に `TextII.diagonalEntryNe f n h` を使うと矛盾します。
-/
TheoremDoc TextII.diagonalEntryNe as "TextII.diagonalEntryNe"

/--
`TextII.diagonalNe f n : TextII.diagonal f ≠ f n`

列全体が等しいと仮定すると `congrFun` で第 n 成分も等しくなります。列挙から対角列が漏れる理由です。
-/
TheoremDoc TextII.diagonalNe as "TextII.diagonalNe"

/--
`TextII.noSurjBitSeq f : ¬ Function.Surjective f`

`f : ℕ → TextII.BitSeq` が全射なら、反転した対角列にも行番号があるはずです。その全射性の証明を渡すと矛盾します。
-/
TheoremDoc TextII.noSurjBitSeq as "TextII.noSurjBitSeq"

/--
`TextII.bitSeqNotCountable : ¬ Countable TextII.BitSeq`

二値列全体は可算ではありません。`TextII.notCountableOfInj` に渡せば、二値列を単射で送れる先も非可算と分かります。
-/
TheoremDoc TextII.bitSeqNotCountable as "TextII.bitSeqNotCountable"

/--
`TextII.notCountableOfInj f : Function.Injective f → ¬ Countable α → ¬ Countable β`

`f : α → β` に対して、単射性と定義域の非可算性をこの順で渡します。終域に番号が振れれば、合成で定義域にも番号が振れてしまいます。
-/
TheoremDoc TextII.notCountableOfInj as "TextII.notCountableOfInj"

/--
`TextII.digitBounds b : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1`

`(TextII.digitBounds b).1` が下界、`(TextII.digitBounds b).2` が上界です。非負の重みを掛ける前に使います。
-/
TheoremDoc TextII.digitBounds as "TextII.digitBounds"

/--
`TextII.geoSummable : Summable (fun n : ℕ => (1 / 3 : ℝ) ^ n)`

公比は 1/3 です。`TextII.scaleSeries` にこの収束を渡して、重みの級数の収束を得ます。
-/
TheoremDoc TextII.geoSummable as "TextII.geoSummable"

/--
`TextII.weightSummable : Summable TextII.weight`

`TextII.compareSeries` の比較先に使います。すべての位置で重みを使い切っても和は有限です。
-/
TheoremDoc TextII.weightSummable as "TextII.weightSummable"

/--
`TextII.weightNonneg n : 0 ≤ TextII.weight n`

`mul_le_mul_of_nonneg_left` の符号条件に渡すと、重みを掛けても不等号の向きを保てます。
-/
TheoremDoc TextII.weightNonneg as "TextII.weightNonneg"

/--
`TextII.termNonneg s n : 0 ≤ TextII.bitTerm s n`

項は非負の重みと 0 または 1 の積です。`TextII.termNonneg s` を渡すと、全添字での非負性が得られます。
-/
TheoremDoc TextII.termNonneg as "TextII.termNonneg"

/--
`TextII.termLe s n : TextII.bitTerm s n ≤ TextII.weight n`

`TextII.termLe s` は各項を重みで上から押さえます。級数の収束と和の評価の両方に使えます。
-/
TheoremDoc TextII.termLe as "TextII.termLe"

/--
`TextII.termSummable s : Summable (TextII.bitTerm s)`

`TextII.firstTerm (TextII.termSummable s)` で三進級数の先頭の項を取り出せます。
-/
TheoremDoc TextII.termSummable as "TextII.termSummable"

/--
`TextII.weightSum : (∑' n : ℕ, TextII.weight n) = 1`

すべての重みの総和です。`TextII.boundSeries` に比較先の和として渡すと、上界が 1 と分かります。
-/
TheoremDoc TextII.weightSum as "TextII.weightSum"

/--
`TextII.ternaryBounds s : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1`

`(TextII.ternaryBounds s).1` は下界、`.2` は上界です。二つ合わせて閉区間への所属を証明できます。
-/
TheoremDoc TextII.ternaryBounds as "TextII.ternaryBounds"

/--
`TextII.termShift s n : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n`

添字を一つ進めると重みが 1/3 倍になります。`TextII.termShift s` は和を比較するための各項の等式です。
-/
TheoremDoc TextII.termShift as "TextII.termShift"

/--
`TextII.tailSum s : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s)`

`rw [TextII.tailSum s]` で第 1 項以降の和を、先頭を除いた列の三進級数の 1/3 倍に直せます。
-/
TheoremDoc TextII.tailSum as "TextII.tailSum"

/--
`TextII.headTail s : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s)`

`rw [TextII.headTail s]` で先頭の寄与と残りの寄与を分けます。先頭が同じ二列なら、共通の項を消せます。
-/
TheoremDoc TextII.headTail as "TextII.headTail"

/--
`TextII.headZeroUpper s : s 0 = false → TextII.ternary s ≤ 1 / 3`

先頭が `false` なら、残りがすべて `true` でも最初の三分の一区間に収まります。
-/
TheoremDoc TextII.headZeroUpper as "TextII.headZeroUpper"

/--
`TextII.headOneLower s : s 0 = true → 2 / 3 ≤ TextII.ternary s`

先頭が `true` なら三進展開の最初の桁は 2 です。残りの寄与は非負なので下界を得ます。
-/
TheoremDoc TextII.headOneLower as "TextII.headOneLower"

/--
`TextII.headMixed a b : a 0 = false → b 0 = true → TextII.ternary a ≠ TextII.ternary b`

`TextII.headMixed a b ha hb` は二列の先頭がこの順で異なるときに使います。先頭の順が逆なら列を入れ替えます。
-/
TheoremDoc TextII.headMixed as "TextII.headMixed"

/--
`TextII.headEq a b : TextII.ternary a = TextII.ternary b → a 0 = b 0`

`TextII.headEq a b h` で実数値の等式から先頭の一致を読み取ります。成分番号についての帰納法の出発点です。
-/
TheoremDoc TextII.headEq as "TextII.headEq"

/--
`TextII.tailEq a b : TextII.ternary a = TextII.ternary b → TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b)`

`TextII.tailEq a b h` で先頭を取り除いても値の等式を保てます。残りの列に帰納法の仮定を使えます。
-/
TheoremDoc TextII.tailEq as "TextII.tailEq"

/--
`TextII.digitEqStep n : (∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) → ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1)`

`TextII.digitEqStep n ih` は、先頭を除いた二列の第 n 成分に仮定を適用し、元の二列の次の成分を比べます。
-/
TheoremDoc TextII.digitEqStep as "TextII.digitEqStep"

/--
`TextII.digitEq n : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n`

`funext n` の後に `TextII.digitEq n a b h` を使うと、成分ごとの等号を示せます。
-/
TheoremDoc TextII.digitEq as "TextII.digitEq"

/--
`TextII.ternaryInj : Function.Injective TextII.ternary`

`TextII.ternaryInj h` は三進級数の値の等式を二値列の等式に戻します。二値列の非可算性を実数に移せます。
-/
TheoremDoc TextII.ternaryInj as "TextII.ternaryInj"

/--
`TextII.realsNotCountable : ¬ Countable ℝ`

`TextII.realsNotCountable h` は、実数全体が可算だという仮定に矛盾を与えます。
-/
TheoremDoc TextII.realsNotCountable as "TextII.realsNotCountable"

/--
`TextII.intervalInj : Function.Injective TextII.ternaryInterval`

`congrArg Subtype.val` で閉区間内の等号を実数の等号に戻せるので、終域を区間に絞っても単射性は保たれます。
-/
TheoremDoc TextII.intervalInj as "TextII.intervalInj"

/--
`TextII.intervalNotCountable : ¬ (Set.Icc (0 : ℝ) 1).Countable`

`Set.Icc (0 : ℝ) 1` の点だけでも、二値列を重複なく受け入れられます。区間の可算性を仮定したときに使えます。
-/
TheoremDoc TextII.intervalNotCountable as "TextII.intervalNotCountable"

/--
`TextII.natRealInj : Function.Injective (Nat.cast : ℕ → ℝ)`

`TextII.sizeLEOfInj` に渡すと、自然数をそのまま実数と見た写像で濃度の大小を比較できます。
-/
TheoremDoc TextII.natRealInj as "TextII.natRealInj"

/--
`TextII.natRealStrict : TextII.SizeLT ℕ ℝ`

`TextII.natRealStrict.1` が自然数から実数への単射の存在、`TextII.natRealStrict.2` が同じ濃度ではないことを表します。
-/
TheoremDoc TextII.natRealStrict as "TextII.natRealStrict"

/--
`TextII.rationalRealsCountable : TextII.rationalReals.Countable`

有理数を実数に埋め込んだ像は可算です。`Set.Countable.union` の一方の仮定として使えます。
-/
TheoremDoc TextII.rationalRealsCountable as "TextII.rationalRealsCountable"

/--
`TextII.rationalIrrationalUnion : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ`

`rw [TextII.rationalIrrationalUnion] at h` で、有理数と無理数の和集合についての仮定を実数全体についての仮定に直せます。
-/
TheoremDoc TextII.rationalIrrationalUnion as "TextII.rationalIrrationalUnion"

/--
`TextII.irrationalRealsNotCountable : ¬ TextII.irrationalReals.Countable`

無理数まで可算だと、その集合と `TextII.rationalReals` の和集合も可算になり、実数の非可算性に反します。
-/
TheoremDoc TextII.irrationalRealsNotCountable as "TextII.irrationalRealsNotCountable"

/--
`TextII.bitsRoundTrip s : TextII.setToBits (TextII.bitsToSet s) = s`

`true` の位置だけを集め、もう一度所属を判定すると元の列が復元されます。列から始める往復です。
-/
TheoremDoc TextII.bitsRoundTrip as "TextII.bitsRoundTrip"

/--
`TextII.setRoundTrip S : TextII.bitsToSet (TextII.setToBits S) = S`

`ext n` で所属を比べます。集合の各元に印を付け、その印のある位置を集め直すと元の集合になります。
-/
TheoremDoc TextII.setRoundTrip as "TextII.setRoundTrip"

/--
`TextII.diagonalSet f : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)}`

`rw [TextII.diagonalSet f]` で、対角成分の反転を「自分の番号を含まない行番号を集める」という条件に読み替えます。
-/
TheoremDoc TextII.diagonalSet as "TextII.diagonalSet"

/--
`TextII.codingLowerThird x : x ≤ 1 → (1 / 3 : ℝ) * x ≤ 1 / 3`

`x` に残りの列の三進級数の値を入れれば、先頭が 0 の場合の上界が得られます。
-/
TheoremDoc TextII.codingLowerThird as "TextII.codingLowerThird"

/--
`TextII.codingUpperThird y : 0 ≤ y → 2 / 3 ≤ (2 / 3 : ℝ) + (1 / 3 : ℝ) * y`

`y` の非負性だけで、先頭の桁が 2 の場合の下界を示せます。
-/
TheoremDoc TextII.codingUpperThird as "TextII.codingUpperThird"

/--
`TextII.codingCancelPrefix c x y : c + (1 / 3 : ℝ) * x = c + (1 / 3 : ℝ) * y → x = y`

`c` は先頭の共通の寄与です。両辺から引いて 3 倍すれば、残りの値を比較できます。
-/
TheoremDoc TextII.codingCancelPrefix as "TextII.codingCancelPrefix"

/--
`TextII.codingZeroPrefix s : s 0 = false → TextII.ternary s = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s)`

`rw [TextII.codingZeroPrefix s h]` で、先頭の寄与が消えた形に直します。
-/
TheoremDoc TextII.codingZeroPrefix as "TextII.codingZeroPrefix"

/--
`TextII.codingOnePrefix s : s 0 = true → TextII.ternary s = (2 / 3 : ℝ) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s)`

`rw [TextII.codingOnePrefix s h]` で、先頭の寄与 2/3 が見える形に直します。
-/
TheoremDoc TextII.codingOnePrefix as "TextII.codingOnePrefix"

/--
`TextII.geometricConverges : 0 ≤ r → r < 1 → Summable (fun n : ℕ => (r : ℝ) ^ n)`

`apply TextII.geometricConverges` の後は公比の下限と上限を順に確かめます。
-/
TheoremDoc TextII.geometricConverges as "TextII.geometricConverges"

/--
`TextII.scaleSeries c : Summable a → Summable (fun n => c * a n)`

`TextII.scaleSeries c ha` は、収束する級数の各項を同じ実数倍にしても収束することを保証します。
-/
TheoremDoc TextII.scaleSeries as "TextII.scaleSeries"

/--
`TextII.compareSeries : Summable b → (∀ n, 0 ≤ a n) → (∀ n, a n ≤ b n) → Summable a`

`TextII.compareSeries hb h0 hle` で、上から押さえる級数の収束を使って小さい側の収束を示します。
-/
TheoremDoc TextII.compareSeries as "TextII.compareSeries"

/--
`TextII.geometricTotal c : 0 ≤ r → r < 1 → (∑' n : ℕ, c * r ^ n) = c * (1 - r)⁻¹`

初項 `c` と公比 `r` を読み取り、二つの不等式を渡すと等比級数の和が得られます。
-/
TheoremDoc TextII.geometricTotal as "TextII.geometricTotal"

/--
`TextII.boundSeries : Summable a → Summable b → (∑' n, b n) = x → (∀ n, 0 ≤ a n) → (∀ n, a n ≤ b n) → 0 ≤ (∑' n, a n) ∧ (∑' n, a n) ≤ x`

二つの収束と比較先の和 `x` を渡した後、各項の非負性と大小関係を示します。和の上下の評価が同時に得られます。
-/
TheoremDoc TextII.boundSeries as "TextII.boundSeries"

/--
`TextII.scaleTotal : Summable b → (∀ n, a n = c * b n) → (∑' n, a n) = c * (∑' n, b n)`

`TextII.scaleTotal hb h` は、各項の等式 `h` から共通の定数を和の外に出します。
-/
TheoremDoc TextII.scaleTotal as "TextII.scaleTotal"

/--
`TextII.firstTerm : Summable a → (∑' n, a n) = a 0 + ∑' n, a (n + 1)`

`rw [TextII.firstTerm ha]` で第 0 項を切り出します。残りの和は添字を 0 から振り直してあります。
-/
TheoremDoc TextII.firstTerm as "TextII.firstTerm"

/--
`positivity`

式を作る数や演算から正・非負などの符号を調べます。
例えば `0 ≤ TextII.weight n` なら、`unfold TextII.weight` で積とべきの形を見せてから `positivity` を使えます。
-/
TacticDoc «positivity»
