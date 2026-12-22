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
  rw [ite_eq_left hz]
  omega
  unfold TextII.intRankZ
  rw [ite_eq_right hz]
  omega

def intRank (z : ℤ) : ℕ := (TextII.intRankZ z).toNat

theorem intRankCast (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  unfold TextII.intRank
  exact Int.toNat_of_nonneg (TextII.intRankNonneg z)

theorem intRankZInj : Function.Injective TextII.intRankZ := by
  intro a b hab
  by_cases ha : 0 < a
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, ite_eq_left ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intRankZ, ite_eq_left ha, ite_eq_right hb] at hab
  omega
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, ite_eq_right ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intRankZ, ite_eq_right ha, ite_eq_right hb] at hab
  omega

theorem intRankInj : Function.Injective TextII.intRank := by
  intro a b hab
  have h := congrArg (Nat.cast : ℕ → ℤ) hab
  rw [TextII.intRankCast a, TextII.intRankCast b] at h
  exact TextII.intRankZInj h

theorem intRankEven (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega
  have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))
  rw [TextII.intRankZ, ite_eq_right hz] at h
  omega

theorem intRankOdd (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega
  have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)
  rw [TextII.intRankZ, ite_eq_left hz] at h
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
  rw [TextII.tri]
  have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring
  rw [h, ih]
  ring

theorem triTwice (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  revert n
  apply TextII.natInduction
  rfl
  exact TextII.triTwiceStep

theorem triMono : Monotone TextII.tri := by
  apply monotone_nat_of_le_succ
  intro n
  change TextII.tri n ≤ TextII.tri n + (n + 1)
  omega

def diagCode (p : ℕ × ℕ) : ℕ := tri (p.1 + p.2) + p.1

theorem diagSeparated (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)
  rw [TextII.tri] at ht
  simp only [TextII.diagCode]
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
  simp only [TextII.diagCode] at h
  rw [hs] at h
  have ha : a = c := by omega
  have hb : b = d := by omega
  rw [ha, hb]

theorem diagNextRow (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  simp only [TextII.diagCode, Nat.add_zero, Nat.zero_add] at h ⊢
  rw [TextII.tri]
  omega

theorem diagNextWithin (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  simp only [TextII.diagCode] at h ⊢
  have hs : a + 1 + b = a + (b + 1) := by omega
  rw [hs]
  omega

theorem diagSurjStep (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  rcases ih with ⟨⟨a, b⟩, h⟩
  rcases b with _ | b
  exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩
  exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩

theorem diagSurj : Function.Surjective TextII.diagCode := by
  unfold Function.Surjective
  apply TextII.natInduction
  exact ⟨(0, 0), rfl⟩
  exact TextII.diagSurjStep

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
  rcases TextII.schroederBernstein (Nat.cast : ℕ → ℚ) f TextII.natRatInj hf with ⟨g, hg⟩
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

theorem block3CountablyInfinite : TextII.CountablyInfinite (ℕ × Fin 3) := by
  exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩

def denominatorRow (q : TextII.PosNat) : Set ℚ := Set.range (fun p : ℤ => (p : ℚ) / (q.val : ℚ))

theorem denominatorRowCountable (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  unfold TextII.denominatorRow
  apply TextII.countableRange

theorem denominatorUnion : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  ext r
  constructor
  intro hr
  exact Set.mem_univ r
  intro hr
  apply Set.mem_iUnion.mpr
  exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩

theorem rationalsByDenominator : Countable ℚ := by
  have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable
  rw [TextII.denominatorUnion] at h
  exact Set.countable_univ_iff.mp h

noncomputable def commonEnumeration (q : TextII.PosNat) (n : ℕ) : ℚ := (TextII.intEquiv.symm n : ℚ) / (q.val : ℚ)

theorem commonEnumerationSurj : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  intro r
  refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩
  simp only [TextII.commonEnumeration]
  rw [TextII.intEquiv.symm_apply_apply]
  exact Rat.num_div_den r

end TextII

/--
`Countable α ↔ ∃ f : α → ℕ, Function.Injective f`

異なる元に異なる自然数を割り当てられるという命題です。有限型や空の型も含みます。`(countable_iff_exists_injective α).mpr` で番号付けを与える問題に変えます。
-/
DefinitionDoc Countable as "Countable"

/--
`Set.Countable S = Countable ↥S`

`S : Set α` の元だけを番号付けします。`S.Countable` の証明には、所属証明を添えた部分型 `↥S` からの単射が使えます。
-/
DefinitionDoc Set.Countable as "Set.Countable"

/--
`TextII.CountablyInfinite α = TextII.SameSize ℕ α`

`Nonempty (ℕ ≃ α)`、つまり自然数とちょうど一対一に対応します。`e : α ≃ ℕ` があるときは `⟨e.symm⟩` を渡します。
-/
DefinitionDoc TextII.CountablyInfinite as "TextII.CountablyInfinite"

/--
`Infinite.natEmbedding α : ℕ ↪ α`

`[Infinite α]` の下で自然数を α に埋め込みます。`(Infinite.natEmbedding α).injective` がその単射性です。全射性は仮定できません。
-/
DefinitionDoc Infinite.natEmbedding as "Infinite.natEmbedding"

/--
`TextII.intRankZ z = if 0 < z then 2 * z - 1 else -2 * z`

正の整数には奇数、0 以下の整数には偶数を割り当てます。`hz : 0 < z` の枝では `rw [TextII.intRankZ, ite_eq_left hz]` で計算します。
-/
DefinitionDoc TextII.intRankZ as "TextII.intRankZ"

/--
`TextII.intRank z = (TextII.intRankZ z).toNat`

整数として計算した番号を自然数に直します。整数の演算に戻して比べるときは `TextII.intRankCast` を使います。
-/
DefinitionDoc TextII.intRank as "TextII.intRank"

/--
`TextII.intEquiv : ℤ ≃ ℕ`

順方向は `TextII.intRank` です。`TextII.intEquiv.symm k` は番号 k の整数を返します。逆写像は `Equiv.ofBijective` で作るので、番号からの具体的な計算には奇偶別の式も使えます。
-/
DefinitionDoc TextII.intEquiv as "TextII.intEquiv"

/--
`TextII.tri 0 = 0, TextII.tri (n + 1) = TextII.tri n + (n + 1)`

0 から n までの和です。`rw [TextII.tri]` で後続の引数を一段だけ展開します。成分の和が n の対角線はこの番号から始まります。
-/
DefinitionDoc TextII.tri as "TextII.tri"

/--
`Monotone f ↔ ∀ ⦃a b : α⦄, a ≤ b → f a ≤ f b`

`f : α → β` が順序を保つことです。等しい出力も許します。`hf : Monotone f` と `h : a ≤ b` から `hf h` で出力を比べます。
-/
DefinitionDoc Monotone as "Monotone"

/--
`TextII.diagCode (a, b) = TextII.tri (a + b) + a`

成分の和で対角線を決め、先頭から第一成分の分だけ進みます。`simp only [TextII.diagCode] at h ⊢` で仮定とゴールの番号を同時に展開できます。
-/
DefinitionDoc TextII.diagCode as "TextII.diagCode"

/--
`TextII.diagEquiv : (ℕ × ℕ) ≃ ℕ`

`TextII.diagCode` の単射性と全射性を `Equiv.ofBijective` でまとめた対応です。番号から組を取り出す向きは `TextII.diagEquiv.symm` です。
-/
DefinitionDoc TextII.diagEquiv as "TextII.diagEquiv"

/--
`TextII.firstIndex e he a = Nat.find (he a)`

`he : Function.Surjective e` のとき、`he a` は `e n = a` を満たす n の存在を保証します。その最小の n について、値の復元には `TextII.firstIndexSpec`、他の番号との比較には `TextII.firstIndexMin` を使います。
-/
DefinitionDoc TextII.firstIndex as "TextII.firstIndex"

/--
`TextII.PosRat = {r : ℚ // 0 < r}`

正の有理数の型です。`r : TextII.PosRat` の値は `r.val`、その正性は `r.property` です。
-/
DefinitionDoc TextII.PosRat as "TextII.PosRat"

/--
`TextII.posFraction (p, q) = ⟨(p.val : ℚ) / (q.val : ℚ), div_pos (TextII.posRatCast p) (TextII.posRatCast q)⟩`

`p q : TextII.PosNat` を正の分数にします。出力の等号は `apply Subtype.ext` で有理数としての等号に帰着できます。
-/
DefinitionDoc TextII.posFraction as "TextII.posFraction"

/--
`TextII.fraction (p, q) = (p : ℚ) / (q.val : ℚ)`

`p : ℤ` と `q : TextII.PosNat` を分子と分母にします。分子に 0 や負の値も許すので、任意の有理数を扱えます。
-/
DefinitionDoc TextII.fraction as "TextII.fraction"

/--
`TextII.unionMap A : (Σ n : ℕ, ↥(A n)) → ↥(⋃ n, A n)`

`⟨n, x⟩` を和集合の元にします。値は `x.val` で、`Set.mem_iUnion.mpr ⟨n, x.property⟩` が和集合への所属を保証します。同じ値が複数の行にあっても構いません。
-/
DefinitionDoc TextII.unionMap as "TextII.unionMap"

/--
`TextII.block3 (a, r) = 3 * a + r.val`

`r : Fin 3` の値は 0、1、2 のいずれかです。番号 m から `m / 3` で組の先頭成分を、`m % 3` で残りの成分の値を復元できます。
-/
DefinitionDoc TextII.block3 as "TextII.block3"

/--
`TextII.denominatorRow q = Set.range (fun p : ℤ => (p : ℚ) / (q.val : ℚ))`

分母を正の自然数 q に固定し、分子を整数全体で動かします。`r ∈ TextII.denominatorRow q` を示すには、その分数が r になる分子を一つ与えます。約分前の分母でも構いません。
-/
DefinitionDoc TextII.denominatorRow as "TextII.denominatorRow"

/--
`TextII.commonEnumeration q n = (TextII.intEquiv.symm n : ℚ) / (q.val : ℚ)`

どの正の分母 q にも同じ整数の列を使います。分子を p にしたいときは `n = TextII.intEquiv p` とし、`TextII.intEquiv.symm_apply_apply` で戻します。
-/
DefinitionDoc TextII.commonEnumeration as "TextII.commonEnumeration"

/--
`Nat.cast : ℕ → ℤ`

ここでは自然数を整数として読みます。行き先の型を指定すると `(Nat.cast : ℕ → ℚ)` のように有理数へも変換できます。`congrArg (Nat.cast : ℕ → ℤ) h` は自然数の等式 h の両辺を整数に移します。
-/
DefinitionDoc Nat.cast as "Nat.cast"

/--
`countable_iff_exists_injective α : Countable α ↔ ∃ f : α → ℕ, Function.Injective f`

`.mp` で可算性から番号付けを取り出し、`.mpr` で単射の存在から可算性を示します。すべての自然数を使い切る必要はありません。
-/
TheoremDoc countable_iff_exists_injective as "countable_iff_exists_injective"

/--
`Countable.exists_injective_nat α : ∃ f : α → ℕ, Function.Injective f`

`[Countable α]` の下で `rcases Countable.exists_injective_nat α with ⟨f, hf⟩` とすると、番号付けとその単射性が手に入ります。
-/
TheoremDoc Countable.exists_injective_nat as "Countable.exists_injective_nat"

/--
`Function.Injective.countable : Function.Injective f → Countable α`

`f : α → β`、`[Countable β]` のとき、`hf.countable` で定義域の可算性を得ます。β に付いた番号を f を通して読み取ります。
-/
TheoremDoc Function.Injective.countable as "Function.Injective.countable"

/--
`finite_or_infinite α : Finite α ∨ Infinite α`

`rcases finite_or_infinite α with hf | hi` で有限の場合と無限の場合に分けます。有限の場合は `letI : Finite α := hf` として型クラスの推論に使えます。
-/
TheoremDoc finite_or_infinite as "finite_or_infinite"

/--
`monotone_nat_of_le_succ : (∀ n : ℕ, f n ≤ f (n + 1)) → Monotone f`

自然数から前順序を備えた型への写像に使えます。`apply monotone_nat_of_le_succ` で任意の二点の比較を隣り合う二点の比較に絞ります。
-/
TheoremDoc monotone_nat_of_le_succ as "monotone_nat_of_le_succ"

/--
`Nat.find_spec H : p (Nat.find H)`

`H : ∃ n : ℕ, p n` と `[DecidablePred p]` の下で、最小の番号自身が条件を満たします。`Nat.find_spec (he a)` で列挙から a を復元します。
-/
TheoremDoc Nat.find_spec as "Nat.find_spec"

/--
`Nat.find_min' H : p m → Nat.find H ≤ m`

`H : ∃ n : ℕ, p n` と `[DecidablePred p]` の下で、`hm : p m` を `Nat.find_min' H hm` に渡します。等号の場合も含む最小性です。
-/
TheoremDoc Nat.find_min' as "Nat.find_min'"

/--
`Function.Surjective.countable : Function.Surjective f → Countable β`

`f : α → β`、`[Countable α]` のとき、`hf.countable` で終域の可算性を得ます。同じ値が何度現れても、すべての値に届けば十分です。
-/
TheoremDoc Function.Surjective.countable as "Function.Surjective.countable"

/--
`exists_surjective_nat α : ∃ e : ℕ → α, Function.Surjective e`

`[Nonempty α]` と `[Countable α]` から列挙を得ます。使わない番号にも値を割り当てるので、空の型には適用できません。
-/
TheoremDoc exists_surjective_nat as "exists_surjective_nat"

/--
`Rat.num_div_den r : (r.num : ℚ) / (r.den : ℚ) = r`

`r : ℚ` の整数の分子と自然数の分母から r を復元します。`rw [Rat.num_div_den] at h` で仮定中の分数をまとめられます。分母の正性は `r.den_pos` です。
-/
TheoremDoc Rat.num_div_den as "Rat.num_div_den"

/--
`Set.countable_iUnion : (∀ i, (A i).Countable) → (⋃ i, A i).Countable`

`A : ι → Set α`、`[Countable ι]` の下で `Set.countable_iUnion hA` を使います。行ごとに番号付けが存在するという情報から一斉に選ぶところで、数学的には可算選択が関わります。
-/
TheoremDoc Set.countable_iUnion as "Set.countable_iUnion"

/--
`Set.countable_univ_iff : (Set.univ : Set α).Countable ↔ Countable α`

`Set.countable_univ_iff.mp h` で全体集合の可算性を型の可算性に移します。逆に `.mpr` なら型から全体集合へ移せます。
-/
TheoremDoc Set.countable_univ_iff as "Set.countable_univ_iff"

/--
`TextII.countableOfInj f : Function.Injective f → Countable α`

`f : α → β` と `[Countable β]` があれば、`TextII.countableOfInj f hf` で α も可算と分かります。β の番号付けと f の合成が単射になるからです。
-/
TheoremDoc TextII.countableOfInj as "TextII.countableOfInj"

/--
`TextII.subsetCountable S : S.Countable`

`[Countable α]` のとき、`S : Set α` の元には α での番号をそのまま使えます。`TextII.subsetCountable S` に S の非空性は要りません。
-/
TheoremDoc TextII.subsetCountable as "TextII.subsetCountable"

/--
`TextII.countablyInfiniteOfCountable α : TextII.CountablyInfinite α`

`[Countable α]` と `[Infinite α]` がそろうと、両向きの単射が得られます。`TextII.schroederBernstein` で全単射を作り、`Equiv.ofBijective` で逆写像を備えた対応にします。
-/
TheoremDoc TextII.countablyInfiniteOfCountable as "TextII.countablyInfiniteOfCountable"

/--
`TextII.countablyInfiniteCountable α : TextII.CountablyInfinite α → Countable α`

`h : TextII.CountablyInfinite α` を渡すと、全単射の逆向きにある α から ℕ への単射を番号付けに使えます。
-/
TheoremDoc TextII.countablyInfiniteCountable as "TextII.countablyInfiniteCountable"

/--
`TextII.countableIffFiniteOrCountablyInfinite α : Countable α ↔ Finite α ∨ TextII.CountablyInfinite α`

`.mp` で可算な型を二つの場合に分けます。`.mpr` に `Or.inl hf` を渡せば有限性から可算性が従います。
-/
TheoremDoc TextII.countableIffFiniteOrCountablyInfinite as "TextII.countableIffFiniteOrCountablyInfinite"

/--
`TextII.intRankNonneg z : 0 ≤ TextII.intRankZ z`

`z : ℤ` の符号によらず番号は非負です。`Int.toNat_of_nonneg (TextII.intRankNonneg z)` によって型変換で番号が失われないことを示せます。
-/
TheoremDoc TextII.intRankNonneg as "TextII.intRankNonneg"

/--
`TextII.intRankCast z : (TextII.intRank z : ℤ) = TextII.intRankZ z`

`rw [TextII.intRankCast z]` で、自然数の番号を整数で計算した式に戻します。符号による場合分けや奇偶の比較に使えます。
-/
TheoremDoc TextII.intRankCast as "TextII.intRankCast"

/--
`TextII.intRankZInj : Function.Injective TextII.intRankZ`

`h : TextII.intRankZ a = TextII.intRankZ b` から `TextII.intRankZInj h` で `a = b` を得ます。正と非正では番号の奇偶が異なります。
-/
TheoremDoc TextII.intRankZInj as "TextII.intRankZInj"

/--
`TextII.intRankInj : Function.Injective TextII.intRank`

`TextII.intRankInj h` は、自然数としての番号が一致する二つの整数が等しいことを示します。整数型への戻し方は `TextII.intRankCast` を参照してください。
-/
TheoremDoc TextII.intRankInj as "TextII.intRankInj"

/--
`TextII.intRankEven k : k % 2 = 0 → TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k`

偶数番号 k に対応する整数を復元します。`hk : k % 2 = 0` のとき `TextII.intRankEven k hk` が原像の条件です。0 も含みます。
-/
TheoremDoc TextII.intRankEven as "TextII.intRankEven"

/--
`TextII.intRankOdd k : k % 2 ≠ 0 → TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k`

奇数番号を 2 で割った商に 1 を加えます。`hk : k % 2 ≠ 0` なら `TextII.intRankOdd k hk` で出力を確かめられます。
-/
TheoremDoc TextII.intRankOdd as "TextII.intRankOdd"

/--
`TextII.intRankSurj : Function.Surjective TextII.intRank`

`rcases TextII.intRankSurj k with ⟨z, hz⟩` で、番号 k の整数 z と等式 `hz : TextII.intRank z = k` が得られます。
-/
TheoremDoc TextII.intRankSurj as "TextII.intRankSurj"

/--
`TextII.integersCountablyInfinite : TextII.CountablyInfinite ℤ`

`TextII.intEquiv.symm` は自然数から整数への対応です。`rcases TextII.integersCountablyInfinite with ⟨e⟩` でもこの向きの全単射を取り出せます。
-/
TheoremDoc TextII.integersCountablyInfinite as "TextII.integersCountablyInfinite"

/--
`TextII.triTwiceStep n : 2 * TextII.tri n = n * (n + 1) → 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1)`

`TextII.triTwiceStep n ih` は三角数の公式を n からその次へ進めます。`TextII.natInduction` の帰納段階にそのまま渡せます。
-/
TheoremDoc TextII.triTwiceStep as "TextII.triTwiceStep"

/--
`TextII.triTwice n : 2 * TextII.tri n = n * (n + 1)`

`rw [TextII.triTwice n]` で三角数の 2 倍を積に直せます。自然数の除算を使わずに対角線の先頭番号を確認できます。
-/
TheoremDoc TextII.triTwice as "TextII.triTwice"

/--
`TextII.triMono : Monotone TextII.tri`

`h : m ≤ n` なら `TextII.triMono h` で `TextII.tri m ≤ TextII.tri n` が得られます。対角線の開始番号の比較に使います。
-/
TheoremDoc TextII.triMono as "TextII.triMono"

/--
`TextII.diagSeparated a b c d : a + b < c + d → TextII.diagCode (a, b) < TextII.diagCode (c, d)`

`TextII.diagSeparated a b c d h` で、成分の和の大小を番号の大小に移します。前の対角線の末尾でも次の先頭には届きません。
-/
TheoremDoc TextII.diagSeparated as "TextII.diagSeparated"

/--
`TextII.diagSame a b c d : TextII.diagCode (a, b) = TextII.diagCode (c, d) → a + b = c + d`

`have hs := TextII.diagSame a b c d h` とすると、二つの組が同じ対角線に載ると分かります。開始番号をそろえれば第一成分を比べられます。
-/
TheoremDoc TextII.diagSame as "TextII.diagSame"

/--
`TextII.diagInj : Function.Injective TextII.diagCode`

`h : TextII.diagCode p = TextII.diagCode q` に対し `TextII.diagInj h` は組の等号 `p = q` を返します。
-/
TheoremDoc TextII.diagInj as "TextII.diagInj"

/--
`TextII.diagNextRow a k : TextII.diagCode (a, 0) = k → TextII.diagCode (0, a + 1) = k + 1`

`TextII.diagNextRow a k h` は対角線の末尾から次の先頭へ進む計算です。新しい対角線の開始番号は古い開始番号に `a + 1` を足したものです。
-/
TheoremDoc TextII.diagNextRow as "TextII.diagNextRow"

/--
`TextII.diagNextWithin a b k : TextII.diagCode (a, b + 1) = k → TextII.diagCode (a + 1, b) = k + 1`

`TextII.diagNextWithin a b k h` は第二成分が正のときに使います。成分の和を変えず、第一成分を 1 増やします。
-/
TheoremDoc TextII.diagNextWithin as "TextII.diagNextWithin"

/--
`TextII.diagSurjStep k : (∃ p, TextII.diagCode p = k) → ∃ p, TextII.diagCode p = k + 1`

`TextII.diagSurjStep k ih` は k の原像をもとに次の原像を作ります。第二成分が 0 かどうかで移動先が変わります。
-/
TheoremDoc TextII.diagSurjStep as "TextII.diagSurjStep"

/--
`TextII.diagSurj : Function.Surjective TextII.diagCode`

`rcases TextII.diagSurj k with ⟨p, hp⟩` とすると、どの自然数 k についてもその番号を持つ組 p を得られます。
-/
TheoremDoc TextII.diagSurj as "TextII.diagSurj"

/--
`TextII.pairsCountablyInfinite : TextII.CountablyInfinite (ℕ × ℕ)`

`TextII.diagEquiv.symm` が自然数から組への全単射です。`rcases TextII.pairsCountablyInfinite with ⟨e⟩` でその向きの対応が得られます。
-/
TheoremDoc TextII.pairsCountablyInfinite as "TextII.pairsCountablyInfinite"

/--
`TextII.firstIndexSpec e he a : e (TextII.firstIndex e he a) = a`

`he : Function.Surjective e` のとき、`rw [TextII.firstIndexSpec e he a]` で最初の出現位置から a に戻せます。最小性の比較には `TextII.firstIndexMin` を使います。
-/
TheoremDoc TextII.firstIndexSpec as "TextII.firstIndexSpec"

/--
`TextII.firstIndexMin e he a n : e n = a → TextII.firstIndex e he a ≤ n`

`he : Function.Surjective e` と `hn : e n = a` から `TextII.firstIndexMin e he a n hn` で、出現位置 n が最初の番号より前にないと分かります。
-/
TheoremDoc TextII.firstIndexMin as "TextII.firstIndexMin"

/--
`TextII.firstIndexInj e he : Function.Injective (TextII.firstIndex e he)`

`he : Function.Surjective e` の下で、最初の番号が等しいという仮定 h に `TextII.firstIndexInj e he h` を使うと元が一致します。
-/
TheoremDoc TextII.firstIndexInj as "TextII.firstIndexInj"

/--
`TextII.countableFromEnumeration e : Function.Surjective e → Countable α`

`e : ℕ → α` に対して `TextII.countableFromEnumeration e he` を使います。列挙に重複があっても最初の位置だけを採用すれば単射になります。
-/
TheoremDoc TextII.countableFromEnumeration as "TextII.countableFromEnumeration"

/--
`TextII.countableRange f : (Set.range f).Countable`

`f : α → β`、`[Countable α]` のとき `apply TextII.countableRange` で値域の可算性を示せます。f 自身の単射性や β 全体の可算性は要りません。
-/
TheoremDoc TextII.countableRange as "TextII.countableRange"

/--
`TextII.countableIffEnumeration α : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e`

`[Nonempty α]` を仮定します。`.mp` で列挙を取り出し、`.mpr` で列挙から可算性を得ます。非空性が必要なのは列挙を作る向きです。
-/
TheoremDoc TextII.countableIffEnumeration as "TextII.countableIffEnumeration"

/--
`TextII.posRatCast n : (0 : ℚ) < (n.val : ℚ)`

`n : TextII.PosNat` の値の正性を有理数に移します。`div_pos (TextII.posRatCast p) (TextII.posRatCast q)` で正の分数の条件を満たせます。
-/
TheoremDoc TextII.posRatCast as "TextII.posRatCast"

/--
`TextII.posRatNumPos r : 0 < r.val.num`

`r : TextII.PosRat` の既約分数の分子は正です。`Int.toNat_of_nonneg (le_of_lt (TextII.posRatNumPos r))` で自然数への変換が値を保つと分かります。
-/
TheoremDoc TextII.posRatNumPos as "TextII.posRatNumPos"

/--
`TextII.posFractionSurj : Function.Surjective TextII.posFraction`

`TextII.posFractionSurj r` は正の有理数 r を表す正の分子と正の分母の組の存在を示します。表し方の一意性は要求しません。
-/
TheoremDoc TextII.posFractionSurj as "TextII.posFractionSurj"

/--
`TextII.positiveRationalsCountable : Countable TextII.PosRat`

`letI : Countable TextII.PosRat := TextII.positiveRationalsCountable` で正の有理数の可算性を型クラスとして使用できます。
-/
TheoremDoc TextII.positiveRationalsCountable as "TextII.positiveRationalsCountable"

/--
`TextII.fractionSurj : Function.Surjective TextII.fraction`

`TextII.fractionSurj r` で任意の有理数 r の表し方を得ます。分子には負の整数も使え、分母の正性は `r.den_pos` で示せます。
-/
TheoremDoc TextII.fractionSurj as "TextII.fractionSurj"

/--
`TextII.rationalsCountable : Countable ℚ`

整数と正の自然数の組からの全射で有理数を数えます。`letI : Countable ℚ := TextII.rationalsCountable` で自然数への単射を取り出せるようになります。
-/
TheoremDoc TextII.rationalsCountable as "TextII.rationalsCountable"

/--
`TextII.natRatInj : Function.Injective (fun n : ℕ => (n : ℚ))`

`TextII.natRatInj h` を使うと、有理数に移した後の等号から元の自然数の等号が得られます。写像は `(Nat.cast : ℕ → ℚ)` とも書けます。
-/
TheoremDoc TextII.natRatInj as "TextII.natRatInj"

/--
`TextII.rationalsCountablyInfinite : TextII.CountablyInfinite ℚ`

`rcases TextII.rationalsCountablyInfinite with ⟨e⟩` で `e : ℕ ≃ ℚ` が得られます。この対応は有理数を大小の順に並べるものではありません。
-/
TheoremDoc TextII.rationalsCountablyInfinite as "TextII.rationalsCountablyInfinite"

/--
`TextII.countableUnion A : (∀ i, (A i).Countable) → (⋃ i, A i).Countable`

`A : ι → Set α` と `[Countable ι]` の下で `TextII.countableUnion A hA` を使えます。各行に単射が存在するという仮定だけから、それらを一斉にそろえる段階に可算選択が関わります。
-/
TheoremDoc TextII.countableUnion as "TextII.countableUnion"

/--
`TextII.unionMapSurj A : Function.Surjective (TextII.unionMap A)`

`A : ℕ → Set α` のとき `TextII.unionMapSurj A x` で、和集合の元 x が載る行とその行の元を得ます。一つの x について存在を示せば十分です。
-/
TheoremDoc TextII.unionMapSurj as "TextII.unionMapSurj"

/--
`TextII.block3Inj : Function.Injective TextII.block3`

`TextII.block3Inj h` は番号の等号から組の等号を返します。3 で割った商と余りはそれぞれ一意です。
-/
TheoremDoc TextII.block3Inj as "TextII.block3Inj"

/--
`TextII.block3Surj : Function.Surjective TextII.block3`

`TextII.block3Surj m` は自然数 m の原像の存在を示します。第二成分は `m % 3 < 3` という証明を添えた余りです。
-/
TheoremDoc TextII.block3Surj as "TextII.block3Surj"

/--
`TextII.block3CountablyInfinite : TextII.CountablyInfinite (ℕ × Fin 3)`

`rcases TextII.block3CountablyInfinite with ⟨e⟩` で番号から商と余りの組に戻す向きの全単射を得ます。
-/
TheoremDoc TextII.block3CountablyInfinite as "TextII.block3CountablyInfinite"

/--
`TextII.denominatorRowCountable q : (TextII.denominatorRow q).Countable`

`q : TextII.PosNat` を一つ固定した行の可算性です。`TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable` とすれば正の分母全部を扱えます。
-/
TheoremDoc TextII.denominatorRowCountable as "TextII.denominatorRowCountable"

/--
`TextII.denominatorUnion : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ`

すべての有理数はどこかの行に載ります。和集合の可算性を得た後に `rw [TextII.denominatorUnion] at h` とすれば全体集合の可算性になります。
-/
TheoremDoc TextII.denominatorUnion as "TextII.denominatorUnion"

/--
`TextII.rationalsByDenominator : Countable ℚ`

分母を固定した行を集めた証明です。`TextII.countableUnion` によって各行の可算性から全体の可算性を導きます。共通の規則を使う証明と比較できます。
-/
TheoremDoc TextII.rationalsByDenominator as "TextII.rationalsByDenominator"

/--
`TextII.commonEnumerationSurj : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2)`

`Function.Surjective.countable TextII.commonEnumerationSurj` で有理数の可算性を得ます。すべての分母で同じ整数の番号付けを使うため、行ごとの列挙を一斉に選ぶ操作を省けます。
-/
TheoremDoc TextII.commonEnumerationSurj as "TextII.commonEnumerationSurj"

/--
`exact_mod_cast h` は、型変換を整理してから証明 h を使います。

例えば `n : TextII.PosNat` に対し、ゴールが `(0 : ℚ) < (n.val : ℚ)` なら `exact_mod_cast n.property` と書けます。逆に、有理数に移した自然数が等しいと分かっていれば、元の自然数の等号も示せます。
-/
TacticDoc «exact_mod_cast»
