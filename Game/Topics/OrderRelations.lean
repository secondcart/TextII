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
  refine ⟨1, ?_⟩
  ring

theorem dvdOrderAnti : TextII.RelAntisymm TextII.dvdOrder := by
  intro a b hab hba
  have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab
  have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba
  apply Subtype.ext
  exact le_antisymm h1 h2

theorem dvdOrderTrans : TextII.RelTrans TextII.dvdOrder := by
  intro a b c hab hbc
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
  refine ⟨hm.1, ?_⟩
  intro b hb
  rcases ht b m with hbm | hmb
  exact hbm
  by_cases heq : m = b
  rw [← heq]
  exact hR.1 m
  exfalso
  exact hm.2 ⟨b, hb, hmb, heq⟩

theorem omitProper {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : X \ {a} ∈ TextII.properSets X := by
  constructor
  intro x hx
  exact hx.1
  intro heq
  rw [← heq] at ha
  exact ha.2 (Set.mem_singleton_iff.mpr rfl)

theorem omitMaximal {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  refine ⟨TextII.omitProper X a ha, ?_⟩
  intro h
  rcases h with ⟨T, hT, hsub, hne⟩
  apply hne
  apply Set.Subset.antisymm hsub
  intro x hx
  refine ⟨hT.1 hx, ?_⟩
  intro hxa
  have heq : x = a := Set.mem_singleton_iff.mp hxa
  subst x
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro y hy
  by_cases hyEq : y = a
  rw [hyEq]
  exact hx
  apply hsub
  refine ⟨hy, ?_⟩
  intro h
  exact hyEq (Set.mem_singleton_iff.mp h)

theorem noUpperOmissions {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  intro h
  rcases h with ⟨T, hT, haT, hbT⟩
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro x hx
  by_cases hxa : x = a
  apply hbT
  subst x
  refine ⟨hx, ?_⟩
  intro h
  exact hne (Set.mem_singleton_iff.mp h)
  apply haT
  refine ⟨hx, ?_⟩
  intro h
  exact hxa (Set.mem_singleton_iff.mp h)

theorem omitTwoNotSubset : ¬ (TextII.X3 \ {2} ⊆ TextII.X3 \ {3}) := by
  intro h
  have hx : (3 : ℕ) ∈ TextII.X3 \ {2} := by norm_num [TextII.X3]
  have hy := h hx
  exact hy.2 (Set.mem_singleton_iff.mpr rfl)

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
  rcases hb with heq | heq
  subst b
  exact hd.1
  subst b
  exact hd.2

theorem sup46 : TextII.SupIn TextII.dvdOrder TextII.B46 TextII.p12 := by
  constructor
  apply (TextII.upper46Iff TextII.p12).mpr
  decide
  intro u hu
  exact (TextII.upper46Iff u).mp hu

theorem p12NotMem : TextII.p12 ∉ TextII.B46 := by
  intro h
  unfold TextII.B46 at h
  rcases h with heq | heq
  have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq
  norm_num at hn
  have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq
  norm_num at hn

end TextII

/-- `TextII.IsPartialRel R = (TextII.RelRefl R ∧ TextII.RelAntisymm R ∧ TextII.RelTrans R)`。半順序の三条件です。`h : TextII.IsPartialRel R` なら、`h.1` が反射性、`h.2.1` が反対称性、`h.2.2` が推移性です。 -/
DefinitionDoc TextII.IsPartialRel as "TextII.IsPartialRel"

/-- `TextII.dvdOrder a b = (a.val ∣ b.val)`。正の自然数を「割り切る」向きに並べます。`a.val` は画面では `↑a` です。`rcases h with ⟨k, hk⟩` で `hk : b.val = a.val * k` が得られます。 -/
DefinitionDoc TextII.dvdOrder as "TextII.dvdOrder"

/-- `TextII.IsTotalRel R = (∀ a b, R a b ∨ R b a)`。任意の二元を比較できます。`rcases ht a b with hab | hba` で比較の向きを分けます。全順序には半順序の条件も必要です。 -/
DefinitionDoc TextII.IsTotalRel as "TextII.IsTotalRel"

/-- `TextII.GreatestIn R B m = (m ∈ B ∧ ∀ b ∈ B, R b m)`。最大元は B のすべての元以上です。`hm.1` は所属、`hm.2 b hb` は `R b m` です。`TextII.MaximalIn` では比較できない元があっても構いません。 -/
DefinitionDoc TextII.GreatestIn as "TextII.GreatestIn"

/-- `TextII.LeastIn R B m = (m ∈ B ∧ ∀ b ∈ B, R m b)`。最小元は B に属し、B のすべての元以下です。`hm.2 b hb` で `R m b` が得られます。 -/
DefinitionDoc TextII.LeastIn as "TextII.LeastIn"

/-- `TextII.MaximalIn R B m = (m ∈ B ∧ ¬ (∃ b ∈ B, R m b ∧ m ≠ b))`。極大元より真に上にある元は B にありません。`hm.2 ⟨b, hb, hmb, hne⟩` は矛盾です。最大元の条件 `∀ b ∈ B, R b m` よりも弱く、ほかの極大元があっても構いません。 -/
DefinitionDoc TextII.MaximalIn as "TextII.MaximalIn"

/-- `TextII.MinimalIn R B m = (m ∈ B ∧ ¬ (∃ b ∈ B, R b m ∧ b ≠ m))`。極小元より真に下にある元は B にありません。`hm.2 ⟨b, hb, hbm, hne⟩` で矛盾を示せます。不等号の向きに合わせて `hne : b ≠ m` を渡します。 -/
DefinitionDoc TextII.MinimalIn as "TextII.MinimalIn"

/-- `TextII.properSets X = {S | S ⊆ X ∧ S ≠ X}`。真部分集合全体です。`h : S ∈ TextII.properSets X` のとき `h.1` は包含、`h.2` は X と異なることの証明です。 -/
DefinitionDoc TextII.properSets as "TextII.properSets"

/-- `TextII.X3 = ({1, 2, 3} : Set ℕ)`。`TextII.X3 \ {3}` は 3 を除いた集合です。`norm_num [TextII.X3]` で具体的な数の所属を確かめられます。 -/
DefinitionDoc TextII.X3 as "TextII.X3"

/-- `TextII.Upper R B u = (∀ b ∈ B, R b u)`。上界は B のどの元以上でもある元です。`hu b hb` で `R b u` が得られます。`u ∈ B` は要求しません。 -/
DefinitionDoc TextII.Upper as "TextII.Upper"

/-- `TextII.Lower R B l = (∀ b ∈ B, R l b)`。下界は B のすべての元以下です。`hl b hb` で `R l b` が得られます。`l ∈ B` は要求しません。 -/
DefinitionDoc TextII.Lower as "TextII.Lower"

/-- `TextII.SupIn R B s = (TextII.Upper R B s ∧ ∀ u, TextII.Upper R B u → R s u)`。上限は上界のうち最小のものです。`hs.1 b hb` で `R b s`、`hs.2 u hu` で `R s u` を得ます。上限が B に属すれば最大元です。 -/
DefinitionDoc TextII.SupIn as "TextII.SupIn"

/-- `TextII.InfIn R B t = (TextII.Lower R B t ∧ ∀ l, TextII.Lower R B l → R l t)`。下限は下界のうち最大のものです。`ht.1 b hb` で `R t b`、`ht.2 l hl` で `R l t` を得ます。 -/
DefinitionDoc TextII.InfIn as "TextII.InfIn"

/-- `TextII.singletons12 = ({{1}, {2}} : Set (Set ℕ))`。元は二つの一点集合です。`Or.inl rfl` で `{1} ∈ TextII.singletons12`、`Or.inr rfl` で `{2} ∈ TextII.singletons12` を示せます。 -/
DefinitionDoc TextII.singletons12 as "TextII.singletons12"

/-- `TextII.X2 = ({1, 2} : Set ℕ)`。`TextII.X2` の元は数です。`Set.powerset TextII.X2` の元はこの二つの数から作った部分集合です。 -/
DefinitionDoc TextII.X2 as "TextII.X2"

/-- `TextII.p4 = (⟨4, by decide⟩ : TextII.PosNat)`。自然数 4 に正である証明を添えた元です。`TextII.p4.val = 4` は `rfl` で示せます。 -/
DefinitionDoc TextII.p4 as "TextII.p4"

/-- `TextII.p6 = (⟨6, by decide⟩ : TextII.PosNat)`。`TextII.dvdOrder TextII.p6 u` は `6 ∣ u.val` と読めます。 -/
DefinitionDoc TextII.p6 as "TextII.p6"

/-- `TextII.p12 = (⟨12, by decide⟩ : TextII.PosNat)`。`TextII.p12.val = 12` です。整除順序で `TextII.B46` の上限を表すときに使います。 -/
DefinitionDoc TextII.p12 as "TextII.p12"

/-- `TextII.B46 = {TextII.p4, TextII.p6}`。`h : b ∈ TextII.B46` を `rcases h with h4 | h6` で分けると、b が 4 の場合と 6 の場合が得られます。 -/
DefinitionDoc TextII.B46 as "TextII.B46"

/-- `TextII.subsetPartial : TextII.IsPartialRel (fun S T : Set α => S ⊆ T)`。包含は半順序です。`TextII.subsetPartial.2.1 S T hST hTS` は相互包含から等号を導きます。 -/
TheoremDoc TextII.subsetPartial as "TextII.subsetPartial"

/-- `TextII.dvdOrderRefl : TextII.RelRefl TextII.dvdOrder`。`TextII.dvdOrderRefl a` は `a.val ∣ a.val` の証明です。 -/
TheoremDoc TextII.dvdOrderRefl as "TextII.dvdOrderRefl"

/-- `TextII.dvdOrderAnti : TextII.RelAntisymm TextII.dvdOrder`。正の自然数が互いに割り切れるとき、`TextII.dvdOrderAnti a b hab hba` で `a = b` を得ます。 -/
TheoremDoc TextII.dvdOrderAnti as "TextII.dvdOrderAnti"

/-- `TextII.dvdOrderTrans : TextII.RelTrans TextII.dvdOrder`。`TextII.dvdOrderTrans a b c hab hbc` は `a.val ∣ b.val` と `b.val ∣ c.val` をつなぎます。 -/
TheoremDoc TextII.dvdOrderTrans as "TextII.dvdOrderTrans"

/-- `TextII.dvdPartial : TextII.IsPartialRel TextII.dvdOrder`。正の自然数の整除は半順序です。`TextII.supUnique TextII.dvdPartial hs ht` で二つの上限を比較できます。 -/
TheoremDoc TextII.dvdPartial as "TextII.dvdPartial"

/-- `TextII.greatestUnique hR hm hn : m = n`。半順序 `hR : TextII.IsPartialRel R` のもとで、`hm : TextII.GreatestIn R B m` と `hn : TextII.GreatestIn R B n` を渡します。 -/
TheoremDoc TextII.greatestUnique as "TextII.greatestUnique"

/-- `TextII.leastUnique hR hm hn : m = n`。同じ半順序と集合について `hm : TextII.LeastIn R B m` と `hn : TextII.LeastIn R B n` があれば最小元は一致します。 -/
TheoremDoc TextII.leastUnique as "TextII.leastUnique"

/-- `TextII.greatestMaximal hR hm : TextII.MaximalIn R B m`。半順序 `hR` と最大元の証明 `hm : TextII.GreatestIn R B m` を渡すと極大性が得られます。 -/
TheoremDoc TextII.greatestMaximal as "TextII.greatestMaximal"

/-- `TextII.leastMinimal hR hm : TextII.MinimalIn R B m`。`hR : TextII.IsPartialRel R` と `hm : TextII.LeastIn R B m` から極小性が従います。 -/
TheoremDoc TextII.leastMinimal as "TextII.leastMinimal"

/-- `TextII.maximalGreatest hR ht hm : TextII.GreatestIn R B m`。半順序と極大性に加えて `ht : TextII.IsTotalRel R` が必要です。証明では等しいかどうかの判定に `by_cases` を使います。 -/
TheoremDoc TextII.maximalGreatest as "TextII.maximalGreatest"

/-- `TextII.omitProper X a ha : X \ {a} ∈ TextII.properSets X`。`ha : a ∈ X` を渡します。`(TextII.omitProper X a ha).2` は、一点を除くと X と一致しないことを表します。 -/
TheoremDoc TextII.omitProper as "TextII.omitProper"

/-- `TextII.omitMaximal X a ha : TextII.MaximalIn (fun S T => S ⊆ T) (TextII.properSets X) (X \ {a})`。`apply TextII.omitMaximal` で残る条件は `a ∈ X` です。証明では除いた点かどうかを `by_cases` で分けます。 -/
TheoremDoc TextII.omitMaximal as "TextII.omitMaximal"

/-- `TextII.omitTwoNotSubset : ¬ (TextII.X3 \ {2} ⊆ TextII.X3 \ {3})`。`apply TextII.omitTwoNotSubset` で矛盾を示すための目標が包含に変わります。第16問では最大元の仮定からその包含を導きます。 -/
TheoremDoc TextII.omitTwoNotSubset as "TextII.omitTwoNotSubset"

/-- `TextII.noUpperOmissions X a b hne : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T`。`hne : a ≠ b` のとき、両方を含む真部分集合はありません。候補 T を含む存在証明を渡すと矛盾します。 -/
TheoremDoc TextII.noUpperOmissions as "TextII.noUpperOmissions"

/-- `TextII.noGreatestProper X a b ha hb hne : ¬ ∃ m, TextII.GreatestIn (fun S T => S ⊆ T) (TextII.properSets X) m`。`ha : a ∈ X`、`hb : b ∈ X`、`hne : a ≠ b` を渡して、真部分集合全体に最大元があるという仮定を退けます。 -/
TheoremDoc TextII.noGreatestProper as "TextII.noGreatestProper"

/-- `TextII.supUnique hR hs ht : s = t`。`hR : TextII.IsPartialRel R`、`hs : TextII.SupIn R B s`、`ht : TextII.SupIn R B t` を渡します。上限が B に属する必要はありません。 -/
TheoremDoc TextII.supUnique as "TextII.supUnique"

/-- `TextII.infUnique hR hs ht : s = t`。`hs : TextII.InfIn R B s` と `ht : TextII.InfIn R B t` に半順序の反対称性を使います。`hR` は半順序の証明です。 -/
TheoremDoc TextII.infUnique as "TextII.infUnique"

/-- `TextII.greatestSup hm : TextII.SupIn R B m`。`hm : TextII.GreatestIn R B m` を渡します。`hm.1` があるため、どの上界も m 以上です。 -/
TheoremDoc TextII.greatestSup as "TextII.greatestSup"

/-- `TextII.supMemGreatest hs hmem : TextII.GreatestIn R B s`。上限の証明 `hs : TextII.SupIn R B s` に `hmem : s ∈ B` を添えると最大元になります。 -/
TheoremDoc TextII.supMemGreatest as "TextII.supMemGreatest"

/-- `TextII.leastInf hm : TextII.InfIn R B m`。`hm : TextII.LeastIn R B m` を渡します。最小元自身が集合に属するので、すべての下界がこの元以下です。 -/
TheoremDoc TextII.leastInf as "TextII.leastInf"

/-- `TextII.singletonUpperIff U : TextII.Upper (fun S T => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U)`。`(TextII.singletonUpperIff U).mp hU` は上界から二つの所属を取り出します。`.mpr` は逆向きです。U は任意の自然数の集合です。 -/
TheoremDoc TextII.singletonUpperIff as "TextII.singletonUpperIff"

/-- `TextII.singletonSup : TextII.SupIn (fun S T => S ⊆ T) TextII.singletons12 {1, 2}`。`TextII.singletonSup.1` が上界の証明で、`TextII.singletonSup.2 U hU` は任意の上界 U が 1 と 2 を含むことを包含で表します。 -/
TheoremDoc TextII.singletonSup as "TextII.singletonSup"

/-- `TextII.singletonLowerIff L : TextII.Lower (fun S T => S ⊆ T) TextII.singletons12 L ↔ L = ∅`。`(TextII.singletonLowerIff L).mp hL` で下界 L は空集合だと分かります。逆向きは `.mpr` です。 -/
TheoremDoc TextII.singletonLowerIff as "TextII.singletonLowerIff"

/-- `TextII.singletonInf : TextII.InfIn (fun S T => S ⊆ T) TextII.singletons12 ∅`。下限は空集合です。`TextII.singletonInf.2 L hL` から `L ⊆ ∅` が得られます。 -/
TheoremDoc TextII.singletonInf as "TextII.singletonInf"

/-- `TextII.intervalWitness u hu : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u < x`。`hu : u < 1` を渡し、`rcases TextII.intervalWitness u hu with ⟨x, hx, hux⟩` で区間内の点と二つの条件を得ます。u は負でも構いません。 -/
TheoremDoc TextII.intervalWitness as "TextII.intervalWitness"

/-- `TextII.openSup : TextII.SupIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 1`。`TextII.openSup.1 x hx` は `x ≤ 1`、`TextII.openSup.2 u hu` は `1 ≤ u` を示します。後者には上界の証明を渡します。 -/
TheoremDoc TextII.openSup as "TextII.openSup"

/-- `TextII.openInf : TextII.InfIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 0`。`TextII.openInf.1 x hx` は `0 ≤ x`、`TextII.openInf.2 l hl` は `l ≤ 0` を示します。下界と区間の点を区別しましょう。 -/
TheoremDoc TextII.openInf as "TextII.openInf"

/-- `TextII.reflectInterval x hx : 1 - x ∈ Set.Ioo (0 : ℝ) 1`。`hx : x ∈ Set.Ioo (0 : ℝ) 1` を渡します。`x > 1 - l` ならこの点は l より小さくなります。 -/
TheoremDoc TextII.reflectInterval as "TextII.reflectInterval"

/-- `TextII.powersetGreatest X : TextII.GreatestIn (fun S T => S ⊆ T) (Set.powerset X) X`。`(TextII.powersetGreatest X).2 S hS` で冪集合の元 S が X に含まれることを取り出せます。 -/
TheoremDoc TextII.powersetGreatest as "TextII.powersetGreatest"

/-- `TextII.powersetLeast X : TextII.LeastIn (fun S T => S ⊆ T) (Set.powerset X) ∅`。`(TextII.powersetLeast X).1` は空集合が X の部分集合であることを示します。 -/
TheoremDoc TextII.powersetLeast as "TextII.powersetLeast"

/-- `TextII.powersetTwoNotTotal : ¬ (∀ S ∈ Set.powerset TextII.X2, ∀ T ∈ Set.powerset TextII.X2, S ⊆ T ∨ T ⊆ S)`。`TextII.powersetTwoNotTotal h` は、冪集合内の任意の二集合を比較できるという仮定 h から矛盾を導きます。 -/
TheoremDoc TextII.powersetTwoNotTotal as "TextII.powersetTwoNotTotal"

/-- `TextII.singletonSubset X a ha : ({a} : Set α) ∈ Set.powerset X`。`ha : a ∈ X` を渡します。`TextII.singletonSubset X a ha` は一点集合が X に含まれることの証明としても使えます。 -/
TheoremDoc TextII.singletonSubset as "TextII.singletonSubset"

/-- `TextII.dvd12Iff u : 12 ∣ u ↔ (4 ∣ u ∧ 6 ∣ u)`。`(TextII.dvd12Iff u).mp h` で二つの整除を得ます。`.mpr` で 12 の倍数であることを示せます。 -/
TheoremDoc TextII.dvd12Iff as "TextII.dvd12Iff"

/-- `TextII.upper46Iff u : TextII.Upper TextII.dvdOrder TextII.B46 u ↔ 12 ∣ u.val`。`(TextII.upper46Iff u).mp hu` は上界から 12 の倍数であることを導きます。画面の `12 ∣ ↑u` は右辺です。 -/
TheoremDoc TextII.upper46Iff as "TextII.upper46Iff"

/-- `TextII.sup46 : TextII.SupIn TextII.dvdOrder TextII.B46 TextII.p12`。`TextII.sup46.1` は 12 が上界であること、`TextII.sup46.2 u hu` は上界 u を 12 が割り切ることを示します。 -/
TheoremDoc TextII.sup46 as "TextII.sup46"

/-- `TextII.p12NotMem : TextII.p12 ∉ TextII.B46`。`TextII.p12NotMem h` は `h : TextII.p12 ∈ TextII.B46` から矛盾を導きます。上限が最大元にならない理由です。 -/
TheoremDoc TextII.p12NotMem as "TextII.p12NotMem"

/-- `Nat.le_of_dvd : 0 < n → m ∣ n → m ≤ n`。`Nat.le_of_dvd hn hmn` では、割られる数 n の正値性を先に渡します。 -/
TheoremDoc Nat.le_of_dvd as "Nat.le_of_dvd"

/-- `le_total a b : a ≤ b ∨ b ≤ a`。全順序で `rcases le_total a b with hab | hba` と使います。等しいときには両方が成り立ちます。 -/
TheoremDoc le_total as "le_total"

/-- `le_max_right a b : b ≤ max a b`。`le_max_right u 0` は `0 ≤ max u 0` を示します。 -/
TheoremDoc le_max_right as "le_max_right"

/-- `le_max_left a b : a ≤ max a b`。`le_max_left u 0` は `u ≤ max u 0` を示します。 -/
TheoremDoc le_max_left as "le_max_left"

/-- `max_lt_iff : max a b < c ↔ a < c ∧ b < c`。`max_lt_iff.mpr ⟨ha, hb⟩` で二つの上からの評価を一つにまとめます。 -/
TheoremDoc max_lt_iff as "max_lt_iff"

/-- `zero_lt_one : 0 < 1`。`have hz : (0 : ℝ) < 1 := zero_lt_one` のように型を指定すると、実数の不等式として使えます。 -/
TheoremDoc zero_lt_one as "zero_lt_one"

/-- `lt_of_not_ge : ¬ a ≥ b → a < b`。全順序で `h : ¬ 1 ≤ u` なら、`lt_of_not_ge h` は `u < 1` を与えます。 -/
TheoremDoc lt_of_not_ge as "lt_of_not_ge"

/-- `sub_lt_self a hb : a - b < a`。実数で `hb : 0 < b` のときに使います。`sub_lt_self 1 hb` は `1 - b < 1` です。 -/
TheoremDoc sub_lt_self as "sub_lt_self"

/-- `Nat.lcm_dvd_iff : Nat.lcm a b ∣ u ↔ a ∣ u ∧ b ∣ u`。`Nat.lcm_dvd_iff.mpr ⟨ha, hb⟩` で二つの整除を最小公倍数の整除にまとめます。 -/
TheoremDoc Nat.lcm_dvd_iff as "Nat.lcm_dvd_iff"
