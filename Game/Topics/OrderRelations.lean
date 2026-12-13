import Game.Topics.EquivalenceRelations
import Init.Data.Nat.Lcm

namespace TextII
set_option autoImplicit false

def IsPartialRel {α : Type*} (R : α → α → Prop) : Prop :=
  RelRefl R ∧ RelAntisymm R ∧ RelTrans R

def dvdOrder (a b : PosNat) : Prop := a.val ∣ b.val

def IsTotalRel {α : Type*} (R : α → α → Prop) : Prop := ∀ a b, R a b ∨ R b a

def GreatestIn {α : Type*} (R : α → α → Prop) (B : Set α) (m : α) : Prop :=
  m ∈ B ∧ ∀ b ∈ B, R b m

def LeastIn {α : Type*} (R : α → α → Prop) (B : Set α) (m : α) : Prop :=
  m ∈ B ∧ ∀ b ∈ B, R m b

def MaximalIn {α : Type*} (R : α → α → Prop) (B : Set α) (m : α) : Prop :=
  m ∈ B ∧ ¬ (∃ b ∈ B, R m b ∧ m ≠ b)

def MinimalIn {α : Type*} (R : α → α → Prop) (B : Set α) (m : α) : Prop :=
  m ∈ B ∧ ¬ (∃ b ∈ B, R b m ∧ b ≠ m)

def properSets {α : Type*} (X : Set α) : Set (Set α) := {S | S ⊆ X ∧ S ≠ X}

def X3 : Set ℕ := {1, 2, 3}

def Upper {α : Type*} (R : α → α → Prop) (B : Set α) (m : α) : Prop :=
  ∀ b ∈ B, R b m

def Lower {α : Type*} (R : α → α → Prop) (B : Set α) (m : α) : Prop :=
  ∀ b ∈ B, R m b

def SupIn {α : Type*} (R : α → α → Prop) (B : Set α) (m : α) : Prop :=
  Upper R B m ∧ ∀ u, Upper R B u → R m u

def InfIn {α : Type*} (R : α → α → Prop) (B : Set α) (m : α) : Prop :=
  Lower R B m ∧ ∀ l, Lower R B l → R l m

def singletons12 : Set (Set ℕ) := {{1}, {2}}

def X2 : Set ℕ := {1, 2}

def p4 : PosNat := ⟨4, by decide⟩

def p6 : PosNat := ⟨6, by decide⟩

def p12 : PosNat := ⟨12, by decide⟩

def B46 : Set PosNat := {p4, p6}

theorem subsetPartial {α : Type*} : TextII.IsPartialRel (fun S T : Set α => S ⊆ T) := by
  unfold TextII.IsPartialRel
  constructor
  intro S x hx
  exact hx
  constructor
  intro S T hST hTS
  exact Set.Subset.antisymm hST hTS
  intro S T V hST hTV x hx
  have hxT : x ∈ T := hST hx
  exact hTV hxT

theorem dvdOrderRefl : TextII.RelRefl TextII.dvdOrder := by
  intro a
  change a.val ∣ a.val
  refine ⟨1, ?_⟩
  ring

theorem dvdOrderAnti : TextII.RelAntisymm TextII.dvdOrder := by
  intro a b hab hba
  change a.val ∣ b.val at hab
  change b.val ∣ a.val at hba
  have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab
  have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba
  apply Subtype.ext
  exact le_antisymm h1 h2

theorem dvdOrderTrans : TextII.RelTrans TextII.dvdOrder := by
  intro a b c hab hbc
  change a.val ∣ b.val at hab
  change b.val ∣ c.val at hbc
  change a.val ∣ c.val
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  refine ⟨k * l, ?_⟩
  rw [hl, hk]
  ring

theorem dvdPartial : TextII.IsPartialRel TextII.dvdOrder := by
  constructor
  exact TextII.dvdOrderRefl
  constructor
  exact TextII.dvdOrderAnti
  exact TextII.dvdOrderTrans

theorem greatestUnique {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) (hn : TextII.GreatestIn R B n) : m = n := by
  have hmn : R m n := hn.2 m hm.1
  have hnm : R n m := hm.2 n hn.1
  exact hR.2.1 m n hmn hnm

theorem leastUnique {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) (hn : TextII.LeastIn R B n) : m = n := by
  have hmn : R m n := hm.2 n hn.1
  have hnm : R n m := hn.2 m hm.1
  exact hR.2.1 m n hmn hnm

theorem greatestMaximal {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) : TextII.MaximalIn R B m := by
  refine ⟨hm.1, ?_⟩
  intro h
  rcases h with ⟨b, hb, hmb, hne⟩
  have hbm : R b m := hm.2 b hb
  exact hne (hR.2.1 m b hmb hbm)

theorem leastMinimal {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) : TextII.MinimalIn R B m := by
  refine ⟨hm.1, ?_⟩
  intro h
  rcases h with ⟨b, hb, hbm, hne⟩
  have hmb : R m b := hm.2 b hb
  exact hne (hR.2.1 b m hbm hmb)

theorem maximalGreatest {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  classical
  refine ⟨hm.1, ?_⟩
  intro b hb
  rcases ht b m with hbm | hmb
  exact hbm
  by_cases heq : m = b
  subst b
  exact hR.1 m
  exfalso
  exact hm.2 ⟨b, hb, hmb, heq⟩

theorem omitProper {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : X \ {a} ∈ TextII.properSets X := by
  change (X \ {a}) ⊆ X ∧ (X \ {a}) ≠ X
  constructor
  intro x hx
  exact hx.1
  intro heq
  rw [← heq] at ha
  exact ha.2 (Set.mem_singleton_iff.mpr rfl)

theorem omitMaximal {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  classical
  refine ⟨TextII.omitProper X a ha, ?_⟩
  intro h
  rcases h with ⟨T, hT, hsub, hne⟩
  change T ⊆ X ∧ T ≠ X at hT
  apply hne
  apply Set.Subset.antisymm hsub
  intro x hx
  change x ∈ X ∧ x ∉ ({a} : Set α)
  refine ⟨hT.1 hx, ?_⟩
  intro hxa
  have heq : x = a := Set.mem_singleton_iff.mp hxa
  subst x
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro y hy
  by_cases hyEq : y = a
  subst y
  exact hx
  apply hsub
  exact ⟨hy, fun h => hyEq (Set.mem_singleton_iff.mp h)⟩

theorem noUpperOmissions {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  classical
  intro h
  rcases h with ⟨T, hT, haT, hbT⟩
  change T ⊆ X ∧ T ≠ X at hT
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro x hx
  by_cases hxa : x = a
  subst x
  apply hbT
  exact ⟨hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩
  apply haT
  exact ⟨hx, fun h => hxa (Set.mem_singleton_iff.mp h)⟩

theorem noGreatestProper {α : Type*} (X : Set α) (a b : α) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) : ¬ ∃ m, TextII.GreatestIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) m := by
  intro h
  rcases h with ⟨m, hm⟩
  apply TextII.noUpperOmissions X a b hne
  refine ⟨m, hm.1, ?_, ?_⟩
  exact hm.2 _ (TextII.omitProper X a ha)
  exact hm.2 _ (TextII.omitProper X b hb)

theorem supUnique {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.SupIn R B s) (ht : TextII.SupIn R B t) : s = t := by
  have hst : R s t := hs.2 t ht.1
  have hts : R t s := ht.2 s hs.1
  exact hR.2.1 s t hst hts

theorem infUnique {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.InfIn R B s) (ht : TextII.InfIn R B t) : s = t := by
  have hst : R s t := ht.2 s hs.1
  have hts : R t s := hs.2 t ht.1
  exact hR.2.1 s t hst hts

theorem greatestSup {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.GreatestIn R B m) : TextII.SupIn R B m := by
  constructor
  exact hm.2
  intro u hu
  exact hu m hm.1

theorem supMemGreatest {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.SupIn R B s) (hmem : s ∈ B) : TextII.GreatestIn R B s := by
  exact ⟨hmem, hs.1⟩

theorem leastInf {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.LeastIn R B m) : TextII.InfIn R B m := by
  constructor
  exact hm.2
  intro l hl
  exact hl m hm.1

theorem singletonUpperIff (U : Set ℕ) : TextII.Upper (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U) := by
  constructor
  intro h
  have h1 : ({1} : Set ℕ) ⊆ U := h {1} (Or.inl rfl)
  have h2 : ({2} : Set ℕ) ⊆ U := h {2} (Or.inr rfl)
  constructor
  exact h1 (Set.mem_singleton_iff.mpr rfl)
  exact h2 (Set.mem_singleton_iff.mpr rfl)
  intro h S hS x hx
  change S = ({1} : Set ℕ) ∨ S = {2} at hS
  rcases hS with heq | heq
  subst S
  have he : x = 1 := Set.mem_singleton_iff.mp hx
  subst x
  exact h.1
  subst S
  have he : x = 2 := Set.mem_singleton_iff.mp hx
  subst x
  exact h.2

theorem singletonSup : TextII.SupIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 ({1, 2} : Set ℕ) := by
  constructor
  apply (TextII.singletonUpperIff _).mpr
  constructor
  simp
  simp
  intro U hU x hx
  have h := (TextII.singletonUpperIff U).mp hU
  change x = 1 ∨ x = 2 at hx
  rcases hx with heq | heq
  subst x
  exact h.1
  subst x
  exact h.2

theorem singletonLowerIff (L : Set ℕ) : TextII.Lower (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 L ↔ L = ∅ := by
  constructor
  intro h
  have h1 : L ⊆ ({1} : Set ℕ) := h {1} (Or.inl rfl)
  have h2 : L ⊆ ({2} : Set ℕ) := h {2} (Or.inr rfl)
  apply Set.Subset.antisymm
  intro x hx
  have he1 : x = 1 := Set.mem_singleton_iff.mp (h1 hx)
  have he2 : x = 2 := Set.mem_singleton_iff.mp (h2 hx)
  exfalso
  omega
  exact Set.empty_subset L
  intro h
  subst L
  intro S hS
  exact Set.empty_subset S

theorem singletonInf : TextII.InfIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 (∅ : Set ℕ) := by
  constructor
  exact (TextII.singletonLowerIff ∅).mpr rfl
  intro L hL
  have he : L = ∅ := (TextII.singletonLowerIff L).mp hL
  subst L
  exact Set.empty_subset ∅

theorem intervalWitness (u : ℝ) (hu : u < 1) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u < x := by
  have h0 : (0 : ℝ) ≤ max u 0 := le_max_right u 0
  have h1 : u ≤ max u 0 := le_max_left u 0
  have hz : (0 : ℝ) < 1 := zero_lt_one
  have ht : max u 0 < 1 := max_lt_iff.mpr ⟨hu, hz⟩
  refine ⟨(max u 0 + 1) / 2, ?_, ?_⟩
  constructor
  linarith
  linarith
  linarith

theorem openSup : TextII.SupIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 1 := by
  constructor
  intro x hx
  exact le_of_lt hx.2
  intro u hu
  by_contra h
  have hu1 : u < 1 := lt_of_not_ge h
  rcases TextII.intervalWitness u hu1 with ⟨x, hx, hux⟩
  have hle : x ≤ u := hu x hx
  linarith

theorem reflectInterval (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  constructor
  linarith
  linarith

theorem openInf : TextII.InfIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 0 := by
  constructor
  intro x hx
  exact le_of_lt hx.1
  intro l hl
  by_contra h
  have hp : 0 < l := lt_of_not_ge h
  have hu : 1 - l < (1 : ℝ) := sub_lt_self 1 hp
  rcases TextII.intervalWitness (1 - l) hu with ⟨x, hx, hux⟩
  have hy : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval x hx
  have hle : l ≤ 1 - x := hl _ hy
  linarith

theorem powersetGreatest {α : Type*} (X : Set α) : TextII.GreatestIn (fun S T : Set α => S ⊆ T) (Set.powerset X) X := by
  constructor
  intro x hx
  exact hx
  intro S hS
  exact hS

theorem powersetLeast {α : Type*} (X : Set α) : TextII.LeastIn (fun S T : Set α => S ⊆ T) (Set.powerset X) ∅ := by
  constructor
  exact Set.empty_subset X
  intro S hS
  exact Set.empty_subset S

theorem singletonSubset {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  intro x hx
  have heq : x = a := Set.mem_singleton_iff.mp hx
  subst x
  exact ha

theorem powersetTwoNotTotal : ¬ (∀ S ∈ Set.powerset TextII.X2, ∀ T ∈ Set.powerset TextII.X2, S ⊆ T ∨ T ⊆ S) := by
  intro h
  have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl
  have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl
  have hs : ({1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 h1
  have ht : ({2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 h2
  rcases h _ hs _ ht with hst | hts
  have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp (hst (Set.mem_singleton_iff.mpr rfl))
  omega
  have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp (hts (Set.mem_singleton_iff.mpr rfl))
  omega

theorem dvd12Iff (u : ℕ) : 12 ∣ u ↔ (4 ∣ u ∧ 6 ∣ u) := by
  have h : Nat.lcm 4 6 = 12 := rfl
  rw [← h]
  exact Nat.lcm_dvd_iff

theorem upper46Iff (u : TextII.PosNat) : TextII.Upper TextII.dvdOrder TextII.B46 u ↔ 12 ∣ u.val := by
  constructor
  intro h
  have h4 : TextII.dvdOrder TextII.p4 u := h TextII.p4 (Or.inl rfl)
  have h6 : TextII.dvdOrder TextII.p6 u := h TextII.p6 (Or.inr rfl)
  apply (TextII.dvd12Iff u.val).mpr
  exact ⟨h4, h6⟩
  intro h b hb
  have hd := (TextII.dvd12Iff u.val).mp h
  change b = TextII.p4 ∨ b = TextII.p6 at hb
  rcases hb with heq | heq
  subst b
  exact hd.1
  subst b
  exact hd.2

theorem sup46 : TextII.SupIn TextII.dvdOrder TextII.B46 TextII.p12 := by
  constructor
  apply (TextII.upper46Iff TextII.p12).mpr
  change (12 : ℕ) ∣ 12
  decide
  intro u hu
  exact (TextII.upper46Iff u).mp hu

theorem p12NotMem : TextII.p12 ∉ TextII.B46 := by
  intro h
  change TextII.p12 = TextII.p4 ∨ TextII.p12 = TextII.p6 at h
  rcases h with heq | heq
  have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq
  norm_num at hn
  have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq
  norm_num at hn

end TextII

/-- 反射性・反対称性・推移性を備える関係。 -/
DefinitionDoc TextII.IsPartialRel as "TextII.IsPartialRel"
/-- 正の自然数の整除関係。 -/
DefinitionDoc TextII.dvdOrder as "TextII.dvdOrder"
/-- 任意の二元が比較可能であること。半順序性は別に必要。 -/
DefinitionDoc TextII.IsTotalRel as "TextII.IsTotalRel"
/-- 集合に属し、そのすべての元以上にある。 -/
DefinitionDoc TextII.GreatestIn as "TextII.GreatestIn"
/-- 集合に属し、そのすべての元以下にある。 -/
DefinitionDoc TextII.LeastIn as "TextII.LeastIn"
/-- 集合に属し、真に大きい元が存在しない。 -/
DefinitionDoc TextII.MaximalIn as "TextII.MaximalIn"
/-- 集合に属し、真に小さい元が存在しない。 -/
DefinitionDoc TextII.MinimalIn as "TextII.MinimalIn"
/-- X の真部分集合全体。 -/
DefinitionDoc TextII.properSets as "TextII.properSets"
/-- 1,2,3 からなる集合。 -/
DefinitionDoc TextII.X3 as "TextII.X3"
/-- B のすべての元以上にある。B に属する必要はない。 -/
DefinitionDoc TextII.Upper as "TextII.Upper"
/-- B のすべての元以下にある。B に属する必要はない。 -/
DefinitionDoc TextII.Lower as "TextII.Lower"
/-- 上界であり、すべての上界以下。 -/
DefinitionDoc TextII.SupIn as "TextII.SupIn"
/-- 下界であり、すべての下界以上。 -/
DefinitionDoc TextII.InfIn as "TextII.InfIn"
/-- 1 の一点集合と 2 の一点集合を元とする集合。 -/
DefinitionDoc TextII.singletons12 as "TextII.singletons12"
/-- 1,2 からなる集合。 -/
DefinitionDoc TextII.X2 as "TextII.X2"
/-- 正の自然数 4。 -/
DefinitionDoc TextII.p4 as "TextII.p4"
/-- 正の自然数 6。 -/
DefinitionDoc TextII.p6 as "TextII.p6"
/-- 正の自然数 12。 -/
DefinitionDoc TextII.p12 as "TextII.p12"
/-- 正の自然数 4 と 6 からなる集合。 -/
DefinitionDoc TextII.B46 as "TextII.B46"
/-- 包含関係は半順序。 -/
TheoremDoc TextII.subsetPartial as "TextII.subsetPartial"
/-- 正の自然数の整除：反射性。 -/
TheoremDoc TextII.dvdOrderRefl as "TextII.dvdOrderRefl"
/-- 正の自然数の整除：反対称性。 -/
TheoremDoc TextII.dvdOrderAnti as "TextII.dvdOrderAnti"
/-- 正の自然数の整除：推移性。 -/
TheoremDoc TextII.dvdOrderTrans as "TextII.dvdOrderTrans"
/-- 正の自然数の整除は半順序。 -/
TheoremDoc TextII.dvdPartial as "TextII.dvdPartial"
/-- 最大元の一意性。 -/
TheoremDoc TextII.greatestUnique as "TextII.greatestUnique"
/-- 最小元の一意性。 -/
TheoremDoc TextII.leastUnique as "TextII.leastUnique"
/-- 最大元なら極大元。 -/
TheoremDoc TextII.greatestMaximal as "TextII.greatestMaximal"
/-- 最小元なら極小元。 -/
TheoremDoc TextII.leastMinimal as "TextII.leastMinimal"
/-- 全順序では極大元が最大元になる。 -/
TheoremDoc TextII.maximalGreatest as "TextII.maximalGreatest"
/-- 一点を除いた集合は真部分集合。 -/
TheoremDoc TextII.omitProper as "TextII.omitProper"
/-- 一点を除いた真部分集合は極大。 -/
TheoremDoc TextII.omitMaximal as "TextII.omitMaximal"
/-- 台集合を制限すると上界が存在しない。 -/
TheoremDoc TextII.noUpperOmissions as "TextII.noUpperOmissions"
/-- 例12.3：真部分集合全体に最大元はない。 -/
TheoremDoc TextII.noGreatestProper as "TextII.noGreatestProper"
/-- 上限の一意性。 -/
TheoremDoc TextII.supUnique as "TextII.supUnique"
/-- 下限の一意性。 -/
TheoremDoc TextII.infUnique as "TextII.infUnique"
/-- 最大元なら上限。 -/
TheoremDoc TextII.greatestSup as "TextII.greatestSup"
/-- 集合に属する上限なら最大元。 -/
TheoremDoc TextII.supMemGreatest as "TextII.supMemGreatest"
/-- 最小元なら下限。 -/
TheoremDoc TextII.leastInf as "TextII.leastInf"
/-- 一点集合二つの上界の条件。 -/
TheoremDoc TextII.singletonUpperIff as "TextII.singletonUpperIff"
/-- 一点集合二つの上限。 -/
TheoremDoc TextII.singletonSup as "TextII.singletonSup"
/-- 確認問題：下界は空集合だけ。 -/
TheoremDoc TextII.singletonLowerIff as "TextII.singletonLowerIff"
/-- 確認問題：下限は空集合。 -/
TheoremDoc TextII.singletonInf as "TextII.singletonInf"
/-- 開区間：上界候補より大きい点を作る。 -/
TheoremDoc TextII.intervalWitness as "TextII.intervalWitness"
/-- 開区間 (0,1) の上限は1。 -/
TheoremDoc TextII.openSup as "TextII.openSup"
/-- 開区間 (0,1) の下限は0。 -/
TheoremDoc TextII.openInf as "TextII.openInf"
/-- 開区間の反転。 -/
TheoremDoc TextII.reflectInterval as "TextII.reflectInterval"
/-- 演習12.4-A：冪集合の最大元。 -/
TheoremDoc TextII.powersetGreatest as "TextII.powersetGreatest"
/-- 演習12.4-B：冪集合の最小元。 -/
TheoremDoc TextII.powersetLeast as "TextII.powersetLeast"
/-- 演習12.4-C：冪集合は全順序でない。 -/
TheoremDoc TextII.powersetTwoNotTotal as "TextII.powersetTwoNotTotal"
/-- 一点集合の包含の補助定理。 -/
TheoremDoc TextII.singletonSubset as "TextII.singletonSubset"
/-- 最小公倍数12の整除条件。 -/
TheoremDoc TextII.dvd12Iff as "TextII.dvd12Iff"
/-- 演習12.5-A：上界は12の正の倍数。 -/
TheoremDoc TextII.upper46Iff as "TextII.upper46Iff"
/-- 演習12.5-B：整除順序での上限は12。 -/
TheoremDoc TextII.sup46 as "TextII.sup46"
/-- 演習12.5-C準備：12は集合に属さない。 -/
TheoremDoc TextII.p12NotMem as "TextII.p12NotMem"
/-- 正の自然数 b を a が割り切るなら a ≤ b。 -/
TheoremDoc Nat.le_of_dvd as "Nat.le_of_dvd"
/-- 部分型の元の値が等しければ元が等しい。 -/
TheoremDoc Subtype.ext as "Subtype.ext"
/-- 全順序で二元は比較可能。 -/
TheoremDoc le_total as "le_total"
/-- 右側の元は最大値以下。 -/
TheoremDoc le_max_right as "le_max_right"
/-- 左側の元は最大値以下。 -/
TheoremDoc le_max_left as "le_max_left"
/-- 最大値が上界より真に小さい条件。 -/
TheoremDoc max_lt_iff as "max_lt_iff"
/-- 0 は 1 より小さい。 -/
TheoremDoc zero_lt_one as "zero_lt_one"
/-- 逆向きの非狭義不等式から狭義不等式を導く。 -/
TheoremDoc lt_of_not_ge as "lt_of_not_ge"
/-- 正の値を引けば真に小さくなる。 -/
TheoremDoc sub_lt_self as "sub_lt_self"
/-- 最小公倍数の整除条件。 -/
TheoremDoc Nat.lcm_dvd_iff as "Nat.lcm_dvd_iff"
