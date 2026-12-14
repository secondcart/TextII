import Game.Topics.CardinalityBijections
import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Monotone.Basic

open Set

namespace TextII
set_option autoImplicit false

theorem countableOfInj {α β : Type*} [Countable β] (f : α → β) (hf : Function.Injective f) : Countable α := by
  rcases Countable.exists_injective_nat β with ⟨g, hg⟩
  apply (countable_iff_exists_injective α).mpr
  refine ⟨g ∘ f, ?_⟩
  exact TextII.compInjective f g hf hg

theorem subsetCountable {α : Type*} [Countable α] (S : Set α) : S.Countable := by
  change Countable ↥S
  exact TextII.countableOfInj (TextII.inclusion S) (TextII.inclusionInjective S)

def CountablyInfinite (α : Type*) : Prop := TextII.SameSize ℕ α

theorem countablyInfiniteOfCountable (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  rcases Countable.exists_injective_nat α with ⟨f, hf⟩
  rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

theorem countablyInfiniteCountable (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  rcases h with ⟨e⟩
  exact Function.Injective.countable e.symm.injective

theorem countableIffFiniteOrCountablyInfinite (α : Type*) : Countable α ↔ Finite α ∨ TextII.CountablyInfinite α := by
  constructor
  intro hc
  letI : Countable α := hc
  rcases finite_or_infinite α with hf | hi
  left
  exact hf
  right
  letI : Infinite α := hi
  exact TextII.countablyInfiniteOfCountable α
  intro h
  rcases h with hf | hi
  letI : Finite α := hf
  infer_instance
  exact TextII.countablyInfiniteCountable α hi

def intRankZ (z : ℤ) : ℤ := if 0 < z then 2 * z - 1 else -2 * z

theorem intRankNonneg (z : ℤ) : 0 ≤ TextII.intRankZ z := by
  by_cases hz : 0 < z
  unfold TextII.intRankZ
  rw [if_pos hz]
  omega
  unfold TextII.intRankZ
  rw [if_neg hz]
  omega

def intRank (z : ℤ) : ℕ := (TextII.intRankZ z).toNat

theorem intRankCast (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  change ((TextII.intRankZ z).toNat : ℤ) = TextII.intRankZ z
  exact Int.toNat_of_nonneg (TextII.intRankNonneg z)

theorem intRankZInj : Function.Injective TextII.intRankZ := by
  intro a b hab
  by_cases ha : 0 < a
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, if_pos ha, if_pos hb] at hab
  omega
  simp only [TextII.intRankZ, if_pos ha, if_neg hb] at hab
  omega
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, if_neg ha, if_pos hb] at hab
  omega
  simp only [TextII.intRankZ, if_neg ha, if_neg hb] at hab
  omega

theorem intRankInj : Function.Injective TextII.intRank := by
  intro a b hab
  have h := congrArg (fun n : ℕ => (n : ℤ)) hab
  change (TextII.intRank a : ℤ) = (TextII.intRank b : ℤ) at h
  rw [TextII.intRankCast a, TextII.intRankCast b] at h
  exact TextII.intRankZInj h

theorem intRankEven (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega
  have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))
  rw [TextII.intRankZ, if_neg hz] at h
  omega

theorem intRankOdd (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega
  have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)
  rw [TextII.intRankZ, if_pos hz] at h
  omega

theorem intRankSurj : Function.Surjective TextII.intRank := by
  intro k
  by_cases hk : k % 2 = 0
  exact ⟨-((k / 2 : ℕ) : ℤ), TextII.intRankEven k hk⟩
  exact ⟨((k / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd k hk⟩

noncomputable def intEquiv : ℤ ≃ ℕ := Equiv.ofBijective TextII.intRank ⟨TextII.intRankInj, TextII.intRankSurj⟩

theorem integersCountablyInfinite : TextII.CountablyInfinite ℤ := by
  exact ⟨TextII.intEquiv.symm⟩

def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem triTwiceStep (n : ℕ) (ih : 2 * TextII.tri n = n * (n + 1)) : 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1) := by
  change 2 * (TextII.tri n + (n + 1)) = (n + 1) * (n + 1 + 1)
  have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring
  rw [h, ih]
  ring

theorem triTwice (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  exact Nat.rec (motive := fun k => 2 * TextII.tri k = k * (k + 1)) rfl TextII.triTwiceStep n

theorem triMono : Monotone TextII.tri := by
  apply monotone_nat_of_le_succ
  intro n
  change TextII.tri n ≤ TextII.tri n + (n + 1)
  omega

def diagCode (p : ℕ × ℕ) : ℕ := tri (p.1 + p.2) + p.1

theorem diagSeparated (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)
  change TextII.tri (a + b) + (a + b + 1) ≤ TextII.tri (c + d) at ht
  change TextII.tri (a + b) + a < TextII.tri (c + d) + c
  omega

theorem diagSame (a b c d : ℕ) (h : TextII.diagCode (a, b) = TextII.diagCode (c, d)) : a + b = c + d := by
  by_contra hn
  by_cases hl : a + b < c + d
  have ht := TextII.diagSeparated a b c d hl
  omega
  have hg : c + d < a + b := by omega
  have ht := TextII.diagSeparated c d a b hg
  omega

theorem diagInj : Function.Injective TextII.diagCode := by
  intro p q h
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  have hs := TextII.diagSame a b c d h
  change TextII.tri (a + b) + a = TextII.tri (c + d) + c at h
  rw [hs] at h
  have ha : a = c := by omega
  have hb : b = d := by omega
  subst c
  subst d
  rfl

theorem diagNextRow (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  change TextII.tri (a + 0) + a = k at h
  change TextII.tri (0 + (a + 1)) + 0 = k + 1
  simp only [Nat.add_zero, Nat.zero_add] at h ⊢
  change TextII.tri a + (a + 1) = k + 1
  omega

theorem diagNextWithin (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  change TextII.tri (a + (b + 1)) + a = k at h
  change TextII.tri (a + 1 + b) + (a + 1) = k + 1
  have hs : a + 1 + b = a + (b + 1) := by omega
  rw [hs]
  omega

theorem diagSurjStep (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  rcases ih with ⟨⟨a, b⟩, h⟩
  rcases b with _ | b
  exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩
  exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩

theorem diagSurj : Function.Surjective TextII.diagCode := by
  intro k
  exact Nat.rec (motive := fun n => ∃ p : ℕ × ℕ, TextII.diagCode p = n) ⟨(0, 0), rfl⟩ TextII.diagSurjStep k

noncomputable def diagEquiv : (ℕ × ℕ) ≃ ℕ := Equiv.ofBijective TextII.diagCode ⟨TextII.diagInj, TextII.diagSurj⟩

theorem pairsCountablyInfinite : TextII.CountablyInfinite (ℕ × ℕ) := by
  exact ⟨TextII.diagEquiv.symm⟩

noncomputable def firstIndex {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : ℕ := by
  classical
  exact Nat.find (he a)

theorem firstIndexSpec {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_spec (he a)

theorem firstIndexMin {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_min' (he a) hn

theorem firstIndexInj {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Function.Injective (TextII.firstIndex e he) := by
  intro a b hab
  have h := congrArg e hab
  rw [TextII.firstIndexSpec e he a, TextII.firstIndexSpec e he b] at h
  exact h

theorem countableFromEnumeration {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  exact Function.Injective.countable (TextII.firstIndexInj e he)

theorem countableRange {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  change Countable ↥(Set.range f)
  exact Function.Surjective.countable (TextII.toRangeSurjective f)

theorem countableIffEnumeration (α : Type*) [Nonempty α] : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e := by
  constructor
  intro hc
  letI : Countable α := hc
  exact exists_surjective_nat α
  intro h
  rcases h with ⟨e, he⟩
  exact TextII.countableFromEnumeration e he

abbrev PosRat := {r : ℚ // 0 < r}

theorem posRatCast (n : TextII.PosNat) : (0 : ℚ) < (n.val : ℚ) := by
  exact_mod_cast n.property

def posFraction (p : TextII.PosNat × TextII.PosNat) : TextII.PosRat := ⟨(p.1.val : ℚ) / (p.2.val : ℚ), div_pos (TextII.posRatCast p.1) (TextII.posRatCast p.2)⟩

theorem posRatNumPos (r : TextII.PosRat) : 0 < r.val.num := by
  have hd : (0 : ℚ) < (r.val.den : ℚ) := by exact_mod_cast r.val.den_pos
  by_contra hn
  have hnq : (r.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn)
  have hbad : (r.val.num : ℚ) / (r.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnq (le_of_lt hd)
  rw [Rat.num_div_den] at hbad
  exact (not_le_of_gt r.property) hbad

theorem posFractionSurj : Function.Surjective TextII.posFraction := by
  intro r
  have hn := TextII.posRatNumPos r
  have hp : 0 < r.val.num.toNat := by omega
  refine ⟨(⟨r.val.num.toNat, hp⟩, ⟨r.val.den, r.val.den_pos⟩), ?_⟩
  apply Subtype.ext
  change (r.val.num.toNat : ℚ) / (r.val.den : ℚ) = r.val
  have hc : (r.val.num.toNat : ℤ) = r.val.num := Int.toNat_of_nonneg (le_of_lt hn)
  have hcq : (r.val.num.toNat : ℚ) = (r.val.num : ℚ) := by exact_mod_cast hc
  rw [hcq]
  exact Rat.num_div_den r.val

theorem positiveRationalsCountable : Countable TextII.PosRat := by
  exact Function.Surjective.countable TextII.posFractionSurj

def fraction (p : ℤ × TextII.PosNat) : ℚ := (p.1 : ℚ) / (p.2.val : ℚ)

theorem fractionSurj : Function.Surjective TextII.fraction := by
  intro r
  refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩
  exact Rat.num_div_den r

theorem rationalsCountable : Countable ℚ := by
  exact Function.Surjective.countable TextII.fractionSurj

theorem natRatInj : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  intro a b h
  change (a : ℚ) = (b : ℚ) at h
  exact_mod_cast h

theorem rationalsCountablyInfinite : TextII.CountablyInfinite ℚ := by
  letI : Countable ℚ := TextII.rationalsCountable
  rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩
  rcases TextII.schroederBernstein (fun n : ℕ => (n : ℚ)) f TextII.natRatInj hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

theorem countableUnion {α ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable := by
  exact Set.countable_iUnion hA

def unionMap {α : Type*} (A : ℕ → Set α) (p : Σ n : ℕ, ↥(A n)) : ↥(⋃ n, A n) := ⟨p.2.val, Set.mem_iUnion.mpr ⟨p.1, p.2.property⟩⟩

theorem unionMapSurj {α : Type*} (A : ℕ → Set α) : Function.Surjective (TextII.unionMap A) := by
  intro x
  rcases Set.mem_iUnion.mp x.property with ⟨n, hn⟩
  refine ⟨⟨n, ⟨x.val, hn⟩⟩, ?_⟩
  apply Subtype.ext
  rfl

def block3 (p : ℕ × Fin 3) : ℕ := 3 * p.1 + p.2.val

theorem block3Inj : Function.Injective TextII.block3 := by
  intro p q h
  rcases p with ⟨a, r⟩
  rcases q with ⟨b, s⟩
  change 3 * a + r.val = 3 * b + s.val at h
  have hr : r.val < 3 := r.isLt
  have hs : s.val < 3 := s.isLt
  have hab : a = b := by omega
  have hrs : r.val = s.val := by omega
  have he : r = s := Fin.ext hrs
  subst b
  subst s
  rfl

theorem block3Surj : Function.Surjective TextII.block3 := by
  intro m
  have hm : m % 3 < 3 := by omega
  refine ⟨(m / 3, ⟨m % 3, hm⟩), ?_⟩
  change 3 * (m / 3) + m % 3 = m
  omega

theorem exercise19_8 : TextII.CountablyInfinite (ℕ × Fin 3) := by
  exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩

def denominatorRow (q : TextII.PosNat) : Set ℚ := Set.range (fun p : ℤ => (p : ℚ) / (q.val : ℚ))

theorem denominatorRowCountable (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  unfold TextII.denominatorRow
  exact TextII.countableRange (fun p : ℤ => (p : ℚ) / (q.val : ℚ))

theorem denominatorUnion : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  apply Set.ext
  intro r
  constructor
  intro hr
  exact Set.mem_univ r
  intro hr
  apply Set.mem_iUnion.mpr
  exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩

theorem exercise19_9 : Countable ℚ := by
  have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable
  rw [TextII.denominatorUnion] at h
  exact Set.countable_univ_iff.mp h

noncomputable def commonEnumeration (q : TextII.PosNat) (n : ℕ) : ℚ := (TextII.intEquiv.symm n : ℚ) / (q.val : ℚ)

theorem commonEnumerationSurj : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  intro r
  refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩
  change (TextII.intEquiv.symm (TextII.intEquiv r.num) : ℚ) / (r.den : ℚ) = r
  rw [TextII.intEquiv.symm_apply_apply]
  exact Rat.num_div_den r

end TextII

/-- 自然数への単射が存在することを表す命題。有限集合も含む。 -/
DefinitionDoc Countable as "Countable"
/-- 集合を部分型とみなした可算性。 -/
DefinitionDoc Set.Countable as "Set.Countable"
/-- 自然数と全単射が存在すること。 -/
DefinitionDoc TextII.CountablyInfinite as "TextII.CountablyInfinite"
/-- 無限型への自然数からの単射。 -/
DefinitionDoc Infinite.natEmbedding as "Infinite.natEmbedding"
/-- 正の整数は奇数、非正整数は偶数に送る0始まりの番号付け。 -/
DefinitionDoc TextII.intRankZ as "TextII.intRankZ"
/-- 非負整数として得た番号を自然数にする。 -/
DefinitionDoc TextII.intRank as "TextII.intRank"
/-- 単射性と全射性から作る整数と自然数の全単射。 -/
DefinitionDoc TextII.intEquiv as "TextII.intEquiv"
/-- 三角数を再帰的に定義する。 -/
DefinitionDoc TextII.tri as "TextII.tri"
/-- 順序を保つ写像であること。 -/
DefinitionDoc Monotone as "Monotone"
/-- 対角線ごとの開始番号に第一成分を足す。 -/
DefinitionDoc TextII.diagCode as "TextII.diagCode"
/-- 対角線順の全単射。 -/
DefinitionDoc TextII.diagEquiv as "TextII.diagEquiv"
/-- 全射の列挙で元が最初に現れる番号。 -/
DefinitionDoc TextII.firstIndex as "TextII.firstIndex"
/-- 正の有理数の部分型。 -/
DefinitionDoc TextII.PosRat as "TextII.PosRat"
/-- 正の分子と分母から正の有理数を作る。 -/
DefinitionDoc TextII.posFraction as "TextII.posFraction"
/-- 符号付きの分子と正の分母から有理数を作る。 -/
DefinitionDoc TextII.fraction as "TextII.fraction"
/-- 所属する集合の添字とその元から、和集合の元を作る。 -/
DefinitionDoc TextII.unionMap as "TextII.unionMap"
/-- 商と余りによる三個ずつの番号付け。 -/
DefinitionDoc TextII.block3 as "TextII.block3"
/-- 分母を固定した有理数の集合。 -/
DefinitionDoc TextII.denominatorRow as "TextII.denominatorRow"
/-- 整数の共通の列挙規則から、分母ごとの列挙を同時に定める。 -/
DefinitionDoc TextII.commonEnumeration as "TextII.commonEnumeration"
/-- 可算性を自然数への単射の存在として展開する。 -/
TheoremDoc countable_iff_exists_injective as "countable_iff_exists_injective"
/-- 可算型から自然数への単射を取り出す。 -/
TheoremDoc Countable.exists_injective_nat as "Countable.exists_injective_nat"
/-- 可算な終域への単射から定義域の可算性を得る。 -/
TheoremDoc Function.Injective.countable as "Function.Injective.countable"
/-- 型が有限か無限かの二つの場合に分ける。 -/
TheoremDoc finite_or_infinite as "finite_or_infinite"
/-- 隣り合う自然数での単調性から全体の単調性を得る。 -/
TheoremDoc monotone_nat_of_le_succ as "monotone_nat_of_le_succ"
/-- 最小番号が指定条件を満たすこと。 -/
TheoremDoc Nat.find_spec as "Nat.find_spec"
/-- 指定条件を満たす任意の番号以上にはならないこと。 -/
TheoremDoc Nat.find_min' as "Nat.find_min'"
/-- 可算型からの全射によって終域も可算になる。 -/
TheoremDoc Function.Surjective.countable as "Function.Surjective.countable"
/-- 空でない可算型は自然数からの全射を持つ。 -/
TheoremDoc exists_surjective_nat as "exists_surjective_nat"
/-- 既約分数の分子を分母で割ると元の有理数になる。 -/
TheoremDoc Rat.num_div_den as "Rat.num_div_den"
/-- 可算な添字型の各集合が可算なら和集合も可算。 -/
TheoremDoc Set.countable_iUnion as "Set.countable_iUnion"
/-- 全体集合の可算性と型の可算性は同値。 -/
TheoremDoc Set.countable_univ_iff as "Set.countable_univ_iff"
/-- 命題19.2：単射による可算性。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.countableOfInj as "TextII.countableOfInj"
/-- 可算集合の部分集合。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.subsetCountable as "TextII.subsetCountable"
/-- 可算かつ無限なら可算無限。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.countablyInfiniteOfCountable as "TextII.countablyInfiniteOfCountable"
/-- 可算無限なら可算。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.countablyInfiniteCountable as "TextII.countablyInfiniteCountable"
/-- 教科書の可算性との整合性。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.countableIffFiniteOrCountablyInfinite as "TextII.countableIffFiniteOrCountablyInfinite"
/-- 整数の番号は非負。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.intRankNonneg as "TextII.intRankNonneg"
/-- 番号を整数に戻す。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.intRankCast as "TextII.intRankCast"
/-- 整数の番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.intRankZInj as "TextII.intRankZInj"
/-- 自然数への番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.intRankInj as "TextII.intRankInj"
/-- 偶数番号の原像。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.intRankEven as "TextII.intRankEven"
/-- 奇数番号の原像。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.intRankOdd as "TextII.intRankOdd"
/-- 整数の番号付けは全射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.intRankSurj as "TextII.intRankSurj"
/-- 命題19.3：整数は可算無限。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.integersCountablyInfinite as "TextII.integersCountablyInfinite"
/-- 三角数の公式：帰納段階。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.triTwiceStep as "TextII.triTwiceStep"
/-- 三角数の公式：帰納法。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.triTwice as "TextII.triTwice"
/-- 三角数の単調性。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.triMono as "TextII.triMono"
/-- 異なる対角線の番号は重ならない。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.diagSeparated as "TextII.diagSeparated"
/-- 等しい番号なら同じ対角線。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.diagSame as "TextII.diagSame"
/-- 対角線の番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.diagInj as "TextII.diagInj"
/-- 全射性の準備：次の対角線へ。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.diagNextRow as "TextII.diagNextRow"
/-- 全射性の準備：同じ対角線を進む。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.diagNextWithin as "TextII.diagNextWithin"
/-- 全射性：帰納段階。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.diagSurjStep as "TextII.diagSurjStep"
/-- 対角線の番号付けは全射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.diagSurj as "TextII.diagSurj"
/-- 定理19.4：自然数の組は可算無限。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.pairsCountablyInfinite as "TextII.pairsCountablyInfinite"
/-- 最初の番号に対応する値。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.firstIndexSpec as "TextII.firstIndexSpec"
/-- 最初の番号の最小性。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.firstIndexMin as "TextII.firstIndexMin"
/-- 最初の番号を取る写像は単射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.firstIndexInj as "TextII.firstIndexInj"
/-- 全射による列挙から可算性。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.countableFromEnumeration as "TextII.countableFromEnumeration"
/-- 命題19.5：可算集合の像は可算。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.countableRange as "TextII.countableRange"
/-- 非空集合の可算性と列挙。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.countableIffEnumeration as "TextII.countableIffEnumeration"
/-- 正の自然数を正の有理数に変換する。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.posRatCast as "TextII.posRatCast"
/-- 正の有理数の分子は正。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.posRatNumPos as "TextII.posRatNumPos"
/-- 正の有理数への分数写像は全射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.posFractionSurj as "TextII.posFractionSurj"
/-- 正の有理数は可算。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.positiveRationalsCountable as "TextII.positiveRationalsCountable"
/-- 符号付き分数写像は全射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.fractionSurj as "TextII.fractionSurj"
/-- 有理数全体は可算。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.rationalsCountable as "TextII.rationalsCountable"
/-- 自然数から有理数への単射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.natRatInj as "TextII.natRatInj"
/-- 定理19.6：有理数は可算無限。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.rationalsCountablyInfinite as "TextII.rationalsCountablyInfinite"
/-- 定理19.7：可算個の可算集合の和。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.countableUnion as "TextII.countableUnion"
/-- 依存する直積から和集合への全射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.unionMapSurj as "TextII.unionMapSurj"
/-- 演習19.8-A：三元集合との直積の単射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.block3Inj as "TextII.block3Inj"
/-- 演習19.8-B：三元集合との直積の全射。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.block3Surj as "TextII.block3Surj"
/-- 演習19.8-C：可算無限性。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.exercise19_8 as "TextII.exercise19_8"
/-- 任意演習19.9-A：分母固定の集合は可算。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.denominatorRowCountable as "TextII.denominatorRowCountable"
/-- 任意演習19.9-B：すべての分母の和集合。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.denominatorUnion as "TextII.denominatorUnion"
/-- 任意演習19.9-C：可算和による有理数の可算性。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.exercise19_9 as "TextII.exercise19_9"
/-- 任意演習19.9-D：共通列挙規則の全射性。各段階で仮定とゴールの対応を確認しましょう。 -/
TheoremDoc TextII.commonEnumerationSurj as "TextII.commonEnumerationSurj"
/-- 型変換を正規化して、仮定と目標の対応を確認する。 -/
TacticDoc «exact_mod_cast»
