import Game.Topics.BasicExercises
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

open Set

namespace TextII
set_option autoImplicit false

def productMap {α β : Type*} (p : Set α × Set β) : Set (α × β) := p.1 ×ˢ p.2

theorem productCross {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  exact ⟨h.1, h'.2⟩

def diagonalTwo : Set (Bool × Bool) := {(false, false), (true, true)}

theorem diagonalTwoMembers : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]

theorem diagonalTwoMissing : (false,true) ∉ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]

theorem productMapNotSurj : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  intro hf
  rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩
  change S ×ˢ T = TextII.diagonalTwo at h
  rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩
  rw [← h] at h00 h11
  have h01 := TextII.productCross S T false true false true h00 h11
  rw [h] at h01
  exact TextII.diagonalTwoMissing h01

theorem productMapUnitSurj (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  intro C
  refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩
  apply Set.ext
  intro p
  rcases p with ⟨a,b⟩
  cases a
  change (() ∈ (Set.univ : Set Unit) ∧ ((),b) ∈ C) ↔ ((),b) ∈ C
  simp

theorem reviewDescendMk {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl

theorem descendInjForward {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  intro a b hab
  have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab
  have hq := hf he
  exact Quotient.exact hq

theorem descendInjBackward {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  intro x y hxy
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rcases TextII.projectionSurjective s y with ⟨b,hb⟩
  rw [← ha, ← hb] at hxy
  rw [← ha, ← hb]
  change f a = f b at hxy
  exact Quotient.sound (hf a b hxy)

theorem descendInjIff {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  constructor
  exact TextII.descendInjForward s f h
  exact TextII.descendInjBackward s f h

theorem descendSurjForward {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  intro y
  rcases hf y with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩

theorem descendSurjIff {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  constructor
  exact TextII.descendSurjForward s f h
  exact TextII.descendSurjective s f h

theorem descendRange {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Set.range (TextII.descend s f h) = Set.range f := by
  ext y
  constructor
  intro hy
  rcases hy with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩
  intro hy
  rcases hy with ⟨a,ha⟩
  exact ⟨TextII.projection s a,ha⟩

theorem reviewRangeFiber {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  exact congrArg (fun y : Set.range f => y.val) h

theorem reviewQuotientRangeInj {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  intro a b h
  exact TextII.reviewRangeFiber f a b h

theorem reviewQuotientRangeSurj {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  exact TextII.toRangeSurjective f

theorem reviewQuotientRangeBijective {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.reviewQuotientRangeInj f
  exact TextII.reviewQuotientRangeSurj f

noncomputable def quotientRangeEquiv {α β : Type*} (f : α → β) : Quotient (fiberSetoid f) ≃ Set.range f := Equiv.ofBijective (quotientToRange f) (reviewQuotientRangeBijective f)

theorem quotientRangeEquivValue {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  rfl

noncomputable def listToFiniteSet {α : Type*} (l : List α) : Finset α := by
  classical
  exact l.toFinset

theorem listToFiniteSetSurj (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  classical
  intro S
  refine ⟨S.toList, ?_⟩
  change S.toList.toFinset = S
  exact Finset.toList_toFinset S

theorem reviewListCountable (α : Type*) [Countable α] : Countable (List α) := by
  infer_instance

theorem reviewFinsetCountable (α : Type*) [Countable α] : Countable (Finset α) := by
  letI : Countable (List α) := TextII.reviewListCountable α
  exact (TextII.listToFiniteSetSurj α).countable

abbrev FiniteSubsets (α : Type*) := {S : Set α // S.Finite}

noncomputable def finiteSubsetToFinset {α : Type*} (S : FiniteSubsets α) : Finset α := S.property.toFinset

theorem finiteSubsetRoundtrip {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  change (S.property.toFinset : Set α) = S.val
  exact Set.Finite.coe_toFinset S.property

theorem finiteSubsetToFinsetInj (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  intro S T h
  apply Subtype.ext
  have he : (TextII.finiteSubsetToFinset S : Set α) = (TextII.finiteSubsetToFinset T : Set α) := congrArg (fun U : Finset α => (U : Set α)) h
  rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he
  exact he

theorem finiteSubsetsCountable (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  letI : Countable (Finset α) := TextII.reviewFinsetCountable α
  exact (TextII.finiteSubsetToFinsetInj α).countable

def lineToPlane (x : ℝ) : ℝ × ℝ := (x, 0)

theorem lineToPlaneInj : Function.Injective TextII.lineToPlane := by
  intro x y h
  exact congrArg (fun p : ℝ × ℝ => p.1) h

theorem reviewRatEnumeration : ∃ e : ℕ → ℚ, Function.Surjective e := by
  exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable

noncomputable def ratEnum : ℕ → ℚ := Classical.choose reviewRatEnumeration

theorem ratEnumSurj : Function.Surjective TextII.ratEnum := by
  exact Classical.choose_spec TextII.reviewRatEnumeration

noncomputable def psi (x : ℝ) : BitSeq := by
  classical
  exact fun n => if (ratEnum n : ℝ) < x then true else false

theorem ratIndexBetween {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩
  rcases TextII.ratEnumSurj q with ⟨n,hn⟩
  refine ⟨n, ?_⟩
  rw [hn]
  exact ⟨hx,hy⟩

theorem psiBitFalse (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  simp [TextII.psi, h]

theorem psiBitTrue (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  simp [TextII.psi, h]

theorem psiNeOfLt {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  intro h
  rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩
  have hb : TextII.psi x n = TextII.psi y n := congrArg (fun s : TextII.BitSeq => s n) h
  have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))
  have h1 := TextII.psiBitTrue y n hy
  exact Bool.noConfusion (h0.symm.trans (hb.trans h1))

theorem psiInj : Function.Injective TextII.psi := by
  intro x y h
  rcases lt_trichotomy x y with hlt | heq | hgt
  exact False.elim (TextII.psiNeOfLt hlt h)
  exact heq
  exact False.elim (TextII.psiNeOfLt hgt h.symm)

def interleave (p : BitSeq × BitSeq) : BitSeq := fun n => if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)

theorem interleaveEven (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  have hm : (2 * n) % 2 = 0 := by omega
  have hd : (2 * n) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]

theorem interleaveOdd (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]

theorem interleaveInj : Function.Injective TextII.interleave := by
  intro p q h
  apply Prod.ext
  funext n
  have he : TextII.interleave p (2 * n) = TextII.interleave q (2 * n) := congrArg (fun s : TextII.BitSeq => s (2 * n)) h
  rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he
  exact he
  funext n
  have he : TextII.interleave p (2 * n + 1) = TextII.interleave q (2 * n + 1) := congrArg (fun s : TextII.BitSeq => s (2 * n + 1)) h
  rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he
  exact he

noncomputable def psiPair (p : ℝ × ℝ) : BitSeq × BitSeq := (psi p.1, psi p.2)

theorem psiPairInj : Function.Injective TextII.psiPair := by
  intro p q h
  apply Prod.ext
  apply TextII.psiInj
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.1) h
  apply TextII.psiInj
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.2) h

noncomputable def planeToLine (p : ℝ × ℝ) : ℝ := ternary (interleave (psiPair p))

theorem planeToLineInj : Function.Injective TextII.planeToLine := by
  intro p q h
  apply TextII.psiPairInj
  apply TextII.interleaveInj
  apply TextII.ternaryInj
  exact h

theorem planeLineSameSize : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  rcases TextII.schroederBernstein TextII.planeToLine TextII.lineToPlane TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

end TextII

/-- 二つの部分集合から直積を作る写像。 -/
DefinitionDoc TextII.productMap as "TextII.productMap"
/-- 二元集合の直積の対角二点。 -/
DefinitionDoc TextII.diagonalTwo as "TextII.diagonalTwo"
/-- 商型から像への全単射を Equiv にまとめる。 -/
DefinitionDoc TextII.quotientRangeEquiv as "TextII.quotientRangeEquiv"
/-- リストから順序と重複を忘れて有限集合を作る。 -/
DefinitionDoc TextII.listToFiniteSet as "TextII.listToFiniteSet"
/-- 有限であることを証明された部分集合の型。 -/
DefinitionDoc TextII.FiniteSubsets as "TextII.FiniteSubsets"
/-- 有限性の証明から Finset に変換する。 -/
DefinitionDoc TextII.finiteSubsetToFinset as "TextII.finiteSubsetToFinset"
/-- 実数直線を平面の横軸へ送る。 -/
DefinitionDoc TextII.lineToPlane as "TextII.lineToPlane"
/-- 有理数の全射的な列挙を一つ選ぶ。 -/
DefinitionDoc TextII.ratEnum as "TextII.ratEnum"
/-- 各有理数との大小関係を無限0–1列として記録する。 -/
DefinitionDoc TextII.psi as "TextII.psi"
/-- 二つの無限列を交互に配置する。 -/
DefinitionDoc TextII.interleave as "TextII.interleave"
/-- 実数の組を比較列の組へ送る。 -/
DefinitionDoc TextII.psiPair as "TextII.psiPair"
/-- 比較列・交互配置・三進級数を合成した写像。 -/
DefinitionDoc TextII.planeToLine as "TextII.planeToLine"
/-- 直積の成分を組み替える。 -/
TheoremDoc TextII.productCross as "TextII.productCross"
/-- 対角二点の所属。 -/
TheoremDoc TextII.diagonalTwoMembers as "TextII.diagonalTwoMembers"
/-- 対角集合に交差する点はない。 -/
TheoremDoc TextII.diagonalTwoMissing as "TextII.diagonalTwoMissing"
/-- 演習29.1：直積を作る写像は一般には全射でない。 -/
TheoremDoc TextII.productMapNotSurj as "TextII.productMapNotSurj"
/-- 片方が一元集合なら全射になる。 -/
TheoremDoc TextII.productMapUnitSurj as "TextII.productMapUnitSurj"
/-- 商型の代表元に対する計算規則。 -/
TheoremDoc TextII.reviewDescendMk as "TextII.reviewDescendMk"
/-- 商型上の単射性から同値関係を得る。 -/
TheoremDoc TextII.descendInjForward as "TextII.descendInjForward"
/-- 同じ値なら同値という条件から単射性。 -/
TheoremDoc TextII.descendInjBackward as "TextII.descendInjBackward"
/-- 演習29.2(1)：商型上の単射性の必要十分条件。 -/
TheoremDoc TextII.descendInjIff as "TextII.descendInjIff"
/-- 商型上の全射性から元の全射性。 -/
TheoremDoc TextII.descendSurjForward as "TextII.descendSurjForward"
/-- 演習29.2(2)：商型上の全射性の必要十分条件。 -/
TheoremDoc TextII.descendSurjIff as "TextII.descendSurjIff"
/-- 商型を経由しても像は変わらない。 -/
TheoremDoc TextII.descendRange as "TextII.descendRange"
/-- 像の元の等号からファイバーの同値関係。 -/
TheoremDoc TextII.reviewRangeFiber as "TextII.reviewRangeFiber"
/-- 単射条件を使って商型から像への単射を再構成。 -/
TheoremDoc TextII.reviewQuotientRangeInj as "TextII.reviewQuotientRangeInj"
/-- 全射条件を使って商型から像への全射を再構成。 -/
TheoremDoc TextII.reviewQuotientRangeSurj as "TextII.reviewQuotientRangeSurj"
/-- 補充演習42.1：商型から像への全単射。 -/
TheoremDoc TextII.reviewQuotientRangeBijective as "TextII.reviewQuotientRangeBijective"
/-- 商型と像の全単射は代表元の値を保つ。 -/
TheoremDoc TextII.quotientRangeEquivValue as "TextII.quotientRangeEquivValue"
/-- 有限列から有限集合への写像は全射。 -/
TheoremDoc TextII.listToFiniteSetSurj as "TextII.listToFiniteSetSurj"
/-- 可算型の有限列全体は可算。 -/
TheoremDoc TextII.reviewListCountable as "TextII.reviewListCountable"
/-- 可算型の有限集合全体は可算。 -/
TheoremDoc TextII.reviewFinsetCountable as "TextII.reviewFinsetCountable"
/-- 有限集合への変換で元の集合を復元する。 -/
TheoremDoc TextII.finiteSubsetRoundtrip as "TextII.finiteSubsetRoundtrip"
/-- 有限部分集合から有限集合への変換は単射。 -/
TheoremDoc TextII.finiteSubsetToFinsetInj as "TextII.finiteSubsetToFinsetInj"
/-- 演習29.3：有限部分集合全体は可算。 -/
TheoremDoc TextII.finiteSubsetsCountable as "TextII.finiteSubsetsCountable"
/-- 実数直線から実数平面への単射。 -/
TheoremDoc TextII.lineToPlaneInj as "TextII.lineToPlaneInj"
/-- 有理数の列挙の存在。 -/
TheoremDoc TextII.reviewRatEnumeration as "TextII.reviewRatEnumeration"
/-- 選んだ有理数の列挙は全射。 -/
TheoremDoc TextII.ratEnumSurj as "TextII.ratEnumSurj"
/-- 異なる実数の間に現れる列挙の添字。 -/
TheoremDoc TextII.ratIndexBetween as "TextII.ratIndexBetween"
/-- 比較条件が偽ならビットは0。 -/
TheoremDoc TextII.psiBitFalse as "TextII.psiBitFalse"
/-- 比較条件が真ならビットは1。 -/
TheoremDoc TextII.psiBitTrue as "TextII.psiBitTrue"
/-- 異なる実数は比較列で区別できる。 -/
TheoremDoc TextII.psiNeOfLt as "TextII.psiNeOfLt"
/-- 実数から無限0–1列への単射。 -/
TheoremDoc TextII.psiInj as "TextII.psiInj"
/-- 偶数添字から第一の列を復元する。 -/
TheoremDoc TextII.interleaveEven as "TextII.interleaveEven"
/-- 奇数添字から第二の列を復元する。 -/
TheoremDoc TextII.interleaveOdd as "TextII.interleaveOdd"
/-- 無限列の交互配置は単射。 -/
TheoremDoc TextII.interleaveInj as "TextII.interleaveInj"
/-- 二つの実数を比較列の組へ送る単射。 -/
TheoremDoc TextII.psiPairInj as "TextII.psiPairInj"
/-- 実数平面から実数直線への単射。 -/
TheoremDoc TextII.planeToLineInj as "TextII.planeToLineInj"
/-- 演習29.4：実数平面と実数直線の濃度は等しい。 -/
TheoremDoc TextII.planeLineSameSize as "TextII.planeLineSameSize"
/-- 有限集合の元をリストに並べ、再び有限集合に戻すと元の集合になります。 -/
TheoremDoc Finset.toList_toFinset as "Finset.toList_toFinset"
/-- 有限性の証明による Finset への変換は、通常の集合に戻すと元の集合に一致します。 -/
TheoremDoc Set.Finite.coe_toFinset as "Set.Finite.coe_toFinset"
/-- 異なる二つの実数の間に有理数が存在します。 -/
TheoremDoc exists_rat_btwn as "exists_rat_btwn"
