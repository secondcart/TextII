import Game.Topics.ChoiceAxiom

open Set

namespace TextII
set_option autoImplicit false

def SuccMapSpec {U : Type*} (E : U → U → Prop) (s : U → U) : Prop :=
  ∀ x : U, TextII.SuccessorSpec E x (s x)
def oneOf {U : Type*} (z : U) (s : U → U) : U := s z
def twoOf {U : Type*} (z : U) (s : U → U) : U := s (s z)
def threeOf {U : Type*} (z : U) (s : U → U) : U := s (s (s z))
def IsInductiveSet {U : Type*} (z : U) (s : U → U) (I : Set U) : Prop :=
  z ∈ I ∧ ∀ x ∈ I, s x ∈ I
def inductiveSubsets {U : Type*} (z : U) (s : U → U) (I : Set U) : Set (Set U) :=
  {J | J ⊆ I ∧ TextII.IsInductiveSet z s J}
def omegaOf {U : Type*} (z : U) (s : U → U) (I : Set U) : Set U :=
  ⋂₀ TextII.inductiveSubsets z s I
def omegaPredicate {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : Set U :=
  {n | n ∈ TextII.omegaOf z s I ∧ P n}
def natMem (m n : ℕ) : Prop := m < n
def positivePart {U : Type*} (z : U) (s : U → U) (I : Set U) : Set U :=
  TextII.omegaOf z s I \ {z}
def adjoinZero {U : Type*} (z : U) (A : Set U) : Set U :=
  {x | x ∈ A ∨ x = z}
def addRec (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => Nat.succ (addRec n k)

theorem selfMemSucc {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  apply (hs x x).mpr
  right
  rfl

theorem memSuccOfMem {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  apply (hs x y).mpr
  left
  exact hy

theorem memOne {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  change E x (s z) ↔ x = z
  rw [hs z x]
  have hn : ¬ E x z := hz x
  simp [hn]

theorem memTwo {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  change E x (s (TextII.oneOf z s)) ↔ _
  rw [hs (TextII.oneOf z s) x]
  rw [TextII.memOne E z s hz hs x]

theorem memThree {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  change E x (s (TextII.twoOf z s)) ↔ _
  rw [hs (TextII.twoOf z s) x]
  rw [TextII.memTwo E z s hz hs x]

theorem oneMemTwo {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  exact TextII.selfMemSucc E s hs (TextII.oneOf z s)

theorem oneSubsetTwo {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  intro x hx
  exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx

theorem firstTwoMem {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  have h0 : z ∈ I := hI.1
  have h1 : s z ∈ I := hI.2 z h0
  have h2 : s (s z) ∈ I := hI.2 (s z) h1
  exact ⟨h1, h2⟩

theorem threeNotMember {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : TextII.threeOf z s ∉ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  intro h
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  apply hNo (TextII.threeOf z s)
  apply (TextII.memThree E z s hz hs (TextII.threeOf z s)).mpr
  rcases h with h0 | h1 | h2
  exact Or.inl (Or.inl h0)
  exact Or.inl (Or.inr h1)
  exact Or.inr h2

theorem firstThreeNotInductive {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  intro hI
  have h2 : TextII.twoOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by simp
  have h3 : TextII.threeOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := hI.2 (TextII.twoOf z s) h2
  exact TextII.threeNotMember E z s hz hs hNo h3

theorem inductiveCandidate {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : I ∈ TextII.inductiveSubsets z s I := by
  constructor
  intro x hx
  exact hx
  exact hI

theorem memOmega {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J := by
  constructor
  intro hx J hJI hJ
  exact Set.mem_sInter.mp hx J ⟨hJI, hJ⟩
  intro hx
  apply Set.mem_sInter.mpr
  intro J hJ
  exact hx J hJ.1 hJ.2

theorem omegaZero {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  apply (TextII.memOmega z s I z).mpr
  intro J hJI hJ
  exact hJ.1

theorem omegaSucc {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) (hx : x ∈ TextII.omegaOf z s I) : s x ∈ TextII.omegaOf z s I := by
  apply (TextII.memOmega z s I (s x)).mpr
  intro J hJI hJ
  have hxJ : x ∈ J := (TextII.memOmega z s I x).mp hx J hJI hJ
  exact hJ.2 x hxJ

theorem omegaInductive {U : Type*} (z : U) (s : U → U) (I : Set U) : TextII.IsInductiveSet z s (TextII.omegaOf z s I) := by
  constructor
  exact TextII.omegaZero z s I
  intro x hx
  exact TextII.omegaSucc z s I x hx

theorem omegaSubsetI {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  intro x hx
  exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)

theorem interInductive {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  constructor
  exact ⟨hI.1, hK.1⟩
  intro x hx
  exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩

theorem natInterSubset {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  intro x hx
  exact hx.1

theorem omegaSubsetAny {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I ⊆ K := by
  intro x hx
  have hSub : I ∩ K ⊆ I := TextII.natInterSubset I K
  have hInd : TextII.IsInductiveSet z s (I ∩ K) := TextII.interInductive z s I K hI hK
  have h : x ∈ I ∩ K := (TextII.memOmega z s I x).mp hx (I ∩ K) hSub hInd
  exact h.2

theorem omegaIndependent {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I = TextII.omegaOf z s K := by
  apply Set.Subset.antisymm
  apply TextII.omegaSubsetAny z s I _ hI
  exact TextII.omegaInductive z s K
  apply TextII.omegaSubsetAny z s K _ hK
  exact TextII.omegaInductive z s I

theorem omegaInductionSet {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hI : TextII.IsInductiveSet z s I) (hSub : A ⊆ TextII.omegaOf z s I) (hA : TextII.IsInductiveSet z s A) : A = TextII.omegaOf z s I := by
  apply Set.Subset.antisymm
  exact hSub
  exact TextII.omegaSubsetAny z s I A hI hA

theorem omegaPredicateSubset {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  intro n hn
  exact hn.1

theorem omegaPredicateInductive {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  constructor
  exact ⟨TextII.omegaZero z s I, h0⟩
  intro n hn
  exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩

theorem omegaInduction {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : ∀ n ∈ TextII.omegaOf z s I, P n := by
  have hsub := TextII.omegaPredicateSubset z s I P
  have hind := TextII.omegaPredicateInductive z s I P h0 hStep
  have heq := TextII.omegaInductionSet z s I _ hI hsub hind
  intro n hn
  rw [← heq] at hn
  exact hn.2

theorem omegaMembersBase {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  intro x hx
  exact False.elim (hz x hx)

theorem omegaMembersStep {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hs : TextII.SuccMapSpec E s) (n : U) (hn : n ∈ TextII.omegaOf z s I) (ih : ∀ x : U, E x n → x ∈ TextII.omegaOf z s I) : ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I := by
  intro x hx
  rcases (hs n x).mp hx with hm | heq
  exact ih x hm
  rw [heq]
  exact hn

theorem omegaMembers {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) : ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I := by
  apply TextII.omegaInduction z s I hI (fun n => ∀ x : U, E x n → x ∈ TextII.omegaOf z s I)
  exact TextII.omegaMembersBase E z s I hz
  exact TextII.omegaMembersStep E z s I hs

theorem adjoinZeroSubset {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) : TextII.adjoinZero z A ⊆ TextII.omegaOf z s I := by
  intro x hx
  rcases hx with ha | heq
  exact (hSub ha).1
  rw [heq]
  exact TextII.omegaZero z s I

theorem adjoinZeroInductive {U : Type*} (z : U) (s : U → U) (A : Set U) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : TextII.IsInductiveSet z s (TextII.adjoinZero z A) := by
  constructor
  exact Or.inr rfl
  intro n hn
  rcases hn with ha | heq
  exact Or.inl (hStep n ha)
  rw [heq]
  exact Or.inl h1

theorem positiveInductionSet {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : A = TextII.positivePart z s I := by
  have hsub := TextII.adjoinZeroSubset z s I A hSub
  have hind := TextII.adjoinZeroInductive z s A h1 hStep
  have heq := TextII.omegaInductionSet z s I _ hI hsub hind
  apply Set.Subset.antisymm
  exact hSub
  intro x hx
  have hxO : x ∈ TextII.omegaOf z s I := hx.1
  rw [← heq] at hxO
  rcases hxO with ha | hz
  exact ha
  exact False.elim (hx.2 hz)

theorem natEmpty : TextII.EmptySpec TextII.natMem 0 := by
  intro x hx
  change x < 0 at hx
  omega

theorem natSuccessor : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  intro x y
  change y < Nat.succ x ↔ y < x ∨ y = x
  omega

theorem succNotZero {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  intro h
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  rw [h] at hx
  exact hz x hx

theorem succEqualMem {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (h : s x = s y) (hne : x ≠ y) : E x y := by
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  rw [h] at hx
  rcases (hs y x).mp hx with hm | heq
  exact hm
  exact False.elim (hne heq)

theorem setSuccInjective {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  intro x y h
  by_contra hn
  have hxy : E x y := TextII.succEqualMem E s hs x y h hn
  have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (Ne.symm hn)
  exact hCycle x y ⟨hxy, hyx⟩

theorem succInjectiveOfFoundation {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  apply TextII.setSuccInjective E s hs
  intro x y
  exact TextII.noTwoCycle E hPair hFound x y

theorem addRecZero (n : ℕ) : TextII.addRec n 0 = n := by
  rfl

theorem addRecSucc (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  rfl

theorem twoPlusTwo : TextII.addRec 2 2 = 4 := by
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]

theorem addRecEqZero (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  rw [TextII.addRecZero, Nat.add_zero]

theorem addRecEqStep (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  rw [TextII.addRecSucc, Nat.add_succ, ih]

theorem addRecEq (n k : ℕ) : TextII.addRec n k = n + k := by
  revert k
  apply TextII.natInduction
  exact TextII.addRecEqZero n
  exact TextII.addRecEqStep n

end TextII

/--
`TextII.SuccMapSpec E s = (∀ x y, E y (s x) ↔ E y x ∨ y = x)`

`hs x y` は後者 `s x` に `y` が入る条件です。`(hs x y).mp` で二つの場合に分け、`.mpr` でどちらか一方から所属を示します。
-/
DefinitionDoc TextII.SuccMapSpec as "TextII.SuccMapSpec"

/--
`TextII.oneOf z s = s z`

`z` を空集合、`s` を後者とすれば、1 の元は 0 だけです。`change E x (s z) ↔ x = z` とすると後者の条件を使えます。
-/
DefinitionDoc TextII.oneOf as "TextII.oneOf"

/--
`TextII.twoOf z s = s (s z)`

2 を 1 の後者として読みます。`E x (TextII.twoOf z s)` の末尾は `E x (s (TextII.oneOf z s))` と書けます。
-/
DefinitionDoc TextII.twoOf as "TextII.twoOf"

/--
`TextII.threeOf z s = s (s (s z))`

`s (TextII.twoOf z s)` と見れば、3 の元を調べるときに 2 の所属条件を再利用できます。
-/
DefinitionDoc TextII.threeOf as "TextII.threeOf"

/--
`TextII.IsInductiveSet z s I = (z ∈ I ∧ ∀ x ∈ I, s x ∈ I)`

`hI.1` が出発点の所属を、`hI.2 x hx` が `x ∈ I` から次の `s x ∈ I` を与えます。
-/
DefinitionDoc TextII.IsInductiveSet as "TextII.IsInductiveSet"

/--
`TextII.inductiveSubsets z s I = {J | J ⊆ I ∧ TextII.IsInductiveSet z s J}`

`J` は集合族の一員です。所属の証明 `hJ` から `hJ.1` で包含を、`hJ.2` で帰納性を取り出します。
-/
DefinitionDoc TextII.inductiveSubsets as "TextII.inductiveSubsets"

/--
`TextII.omegaOf z s I = ⋂₀ TextII.inductiveSubsets z s I`

`I` の中のすべての帰納的部分集合に共通する元を集めます。`TextII.memOmega` を使うと、一つ一つの候補への所属に言い換えられます。
-/
DefinitionDoc TextII.omegaOf as "TextII.omegaOf"

/--
`TextII.omegaPredicate z s I P = {n | n ∈ TextII.omegaOf z s I ∧ P n}`

`hn` がこの集合への所属なら、`hn.1` で ω への所属、`hn.2` で `P n` が得られます。性質に関する帰納法を集合の問題に移せます。
-/
DefinitionDoc TextII.omegaPredicate as "TextII.omegaPredicate"

/--
`TextII.natMem m n = (m < n)`

自然数を小さい数すべての集合と見るモデルです。`h : TextII.natMem m n` は `change m < n at h` で不等式に戻せます。
-/
DefinitionDoc TextII.natMem as "TextII.natMem"

/--
`TextII.positivePart z s I = TextII.omegaOf z s I \ {z}`

`hx` がこの差集合への所属なら、`hx.1` は ω への所属、`hx.2` は `x ∉ {z}` を表します。
-/
DefinitionDoc TextII.positivePart as "TextII.positivePart"

/--
`TextII.adjoinZero z A = {x | x ∈ A ∨ x = z}`

`rcases hx with ha | heq` で、もとの `A` に入る場合と `z` に等しい場合に分けます。
-/
DefinitionDoc TextII.adjoinZero as "TextII.adjoinZero"

/--
`TextII.addRec n (k + 1) = Nat.succ (TextII.addRec n k)`

初期値は `TextII.addRec n 0 = n` です。第一引数を固定し、第二引数を一つ減らすたびに結果に `Nat.succ` を一つ付けます。
-/
DefinitionDoc TextII.addRec as "TextII.addRec"

/--
`TextII.selfMemSucc E s : TextII.SuccMapSpec E s → ∀ x : U, E x (s x)`

`TextII.selfMemSucc E s hs x` は後者の条件の右側に `x = x` を入れた結果です。`x` の元が一つもなくても使えます。
-/
TheoremDoc TextII.selfMemSucc as "TextII.selfMemSucc"

/--
`TextII.memSuccOfMem E s : TextII.SuccMapSpec E s → ∀ x y : U, E y x → E y (s x)`

`TextII.memSuccOfMem E s hs x y hy` は `hy : E y x` を後者への所属に移します。後者の条件の左側を使います。
-/
TheoremDoc TextII.memSuccOfMem as "TextII.memSuccOfMem"

/--
`TextII.memOne E z s : TextII.EmptySpec E z → TextII.SuccMapSpec E s → ∀ x : U, (E x (TextII.oneOf z s) ↔ x = z)`

`rw [TextII.memOne E z s hz hs x]` で、1 への所属を 0 との等号に直します。空性 `hz` で古い元の可能性が消えます。
-/
TheoremDoc TextII.memOne as "TextII.memOne"

/--
`TextII.memTwo E z s : TextII.EmptySpec E z → TextII.SuccMapSpec E s → ∀ x : U, (E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s)`

`(TextII.memTwo E z s hz hs x).mp hx` で、2 の元 `x` が 0 か 1 のどちらかだと分かります。
-/
TheoremDoc TextII.memTwo as "TextII.memTwo"

/--
`TextII.memThree E z s : TextII.EmptySpec E z → TextII.SuccMapSpec E s → ∀ x : U, (E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s)`

`(TextII.memThree E z s hz hs x).mpr` に、`x` が 0、1、2 のどれかに等しいという証明を渡します。最初の二つが括弧の中です。
-/
TheoremDoc TextII.memThree as "TextII.memThree"

/--
`TextII.oneMemTwo E z s : TextII.SuccMapSpec E s → E (TextII.oneOf z s) (TextII.twoOf z s)`

`TextII.oneMemTwo E z s hs` は 1 自身が 2 に属することを表します。`x` がその後者に入る事実を 1 に使います。
-/
TheoremDoc TextII.oneMemTwo as "TextII.oneMemTwo"

/--
`TextII.oneSubsetTwo E z s : TextII.SuccMapSpec E s → TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s)`

`TextII.oneSubsetTwo E z s hs x hx` は、1 の任意の元 `x` が 2 にも属することを示します。`ObjectSubset` は元を一つずつ比べる関係です。
-/
TheoremDoc TextII.oneSubsetTwo as "TextII.oneSubsetTwo"

/--
`TextII.firstTwoMem z s I : TextII.IsInductiveSet z s I → s z ∈ I ∧ s (s z) ∈ I`

`(TextII.firstTwoMem z s I hI).2` で 2 の所属が得られます。帰納的集合の条件を `z` から二度使います。
-/
TheoremDoc TextII.firstTwoMem as "TextII.firstTwoMem"

/--
`TextII.threeNotMember E z s : TextII.EmptySpec E z → TextII.SuccMapSpec E s → (∀ x : U, ¬ E x x) → TextII.threeOf z s ∉ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U)`

`hNo` はすべての自己所属を禁じます。`TextII.threeNotMember E z s hz hs hNo` は 3 が候補のどれかなら自分に属してしまうことを使います。
-/
TheoremDoc TextII.threeNotMember as "TextII.threeNotMember"

/--
`TextII.firstThreeNotInductive E z s : TextII.EmptySpec E z → TextII.SuccMapSpec E s → (∀ x : U, ¬ E x x) → ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U)`

`TextII.firstThreeNotInductive E z s hz hs hNo` は、2 は含むのにその後者が抜けていることから帰納性を否定します。
-/
TheoremDoc TextII.firstThreeNotInductive as "TextII.firstThreeNotInductive"

/--
`TextII.inductiveCandidate z s I : TextII.IsInductiveSet z s I → I ∈ TextII.inductiveSubsets z s I`

`TextII.inductiveCandidate z s I hI` は族の一員として `I` 自身を指定する証明です。包含には `I ⊆ I` を使います。
-/
TheoremDoc TextII.inductiveCandidate as "TextII.inductiveCandidate"

/--
`TextII.memOmega z s I x : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J`

`(TextII.memOmega z s I x).mp hx J hJI hJ` で `x ∈ J` を取り出します。逆向きでは任意の候補 `J` への所属を示します。
-/
TheoremDoc TextII.memOmega as "TextII.memOmega"

/--
`TextII.omegaZero z s I : z ∈ TextII.omegaOf z s I`

`TextII.omegaZero z s I` はどの候補にも `z` が属することから従います。ここでは `I` の帰納性を仮定しません。
-/
TheoremDoc TextII.omegaZero as "TextII.omegaZero"

/--
`TextII.omegaSucc z s I x : x ∈ TextII.omegaOf z s I → s x ∈ TextII.omegaOf z s I`

`TextII.omegaSucc z s I x hx` は、すべての候補で `x` から `s x` へ進みます。
-/
TheoremDoc TextII.omegaSucc as "TextII.omegaSucc"

/--
`TextII.omegaInductive z s I : TextII.IsInductiveSet z s (TextII.omegaOf z s I)`

`TextII.omegaInductive z s I` は、共通部分そのものを帰納的集合として使うための証明です。
-/
TheoremDoc TextII.omegaInductive as "TextII.omegaInductive"

/--
`TextII.omegaSubsetI z s I : TextII.IsInductiveSet z s I → TextII.omegaOf z s I ⊆ I`

`TextII.omegaSubsetI z s I hI hx` は `x ∈ ω` を `x ∈ I` に移します。`hI` があるので `I` 自身も共通部分を取る族に入ります。
-/
TheoremDoc TextII.omegaSubsetI as "TextII.omegaSubsetI"

/--
`TextII.interInductive z s I K : TextII.IsInductiveSet z s I → TextII.IsInductiveSet z s K → TextII.IsInductiveSet z s (I ∩ K)`

`TextII.interInductive z s I K hI hK` では、`I` と `K` の両方で同じ後者を取ります。二つの集合の間の包含は不要です。
-/
TheoremDoc TextII.interInductive as "TextII.interInductive"

/--
`TextII.natInterSubset I K : I ∩ K ⊆ I`

`TextII.natInterSubset I K hx` は共通部分への所属 `hx` の左成分です。`I ∩ K` を `I` の部分集合として使えます。
-/
TheoremDoc TextII.natInterSubset as "TextII.natInterSubset"

/--
`TextII.omegaSubsetAny z s I K : TextII.IsInductiveSet z s I → TextII.IsInductiveSet z s K → TextII.omegaOf z s I ⊆ K`

`TextII.omegaSubsetAny z s I K hI hK` は ω の最小性です。`K ⊆ I` が分からなくても、候補として `I ∩ K` を使えます。
-/
TheoremDoc TextII.omegaSubsetAny as "TextII.omegaSubsetAny"

/--
`TextII.omegaIndependent z s I K : TextII.IsInductiveSet z s I → TextII.IsInductiveSet z s K → TextII.omegaOf z s I = TextII.omegaOf z s K`

`rw [TextII.omegaIndependent z s I K hI hK]` で、出発点だけを `I` から `K` に替えられます。`z` と `s` は固定します。
-/
TheoremDoc TextII.omegaIndependent as "TextII.omegaIndependent"

/--
`TextII.omegaInductionSet z s I A : TextII.IsInductiveSet z s I → A ⊆ TextII.omegaOf z s I → TextII.IsInductiveSet z s A → A = TextII.omegaOf z s I`

`TextII.omegaInductionSet z s I A hI hSub hA` で、帰納的な部分集合 `A` が ω を尽くすと分かります。
-/
TheoremDoc TextII.omegaInductionSet as "TextII.omegaInductionSet"

/--
`TextII.omegaPredicateSubset z s I P : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I`

`TextII.omegaPredicateSubset z s I P` は性質を満たす元を集めた集合から ω への包含です。逆向きの包含が帰納法の目標になります。
-/
TheoremDoc TextII.omegaPredicateSubset as "TextII.omegaPredicateSubset"

/--
`TextII.omegaPredicateInductive z s I P : P z → (∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) → TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P)`

`TextII.omegaPredicateInductive z s I P h0 hStep` は、基底と帰納段階を集合の帰納性にまとめます。帰納段階では `n ∈ ω` と `P n` の両方を使えます。
-/
TheoremDoc TextII.omegaPredicateInductive as "TextII.omegaPredicateInductive"

/--
`TextII.omegaInduction z s I : TextII.IsInductiveSet z s I → ∀ P : U → Prop, P z → (∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) → ∀ n ∈ TextII.omegaOf z s I, P n`

`apply TextII.omegaInduction z s I hI P` で ω 上の全称命題を基底と帰納段階に分けます。`U` と所属の条件はそのままです。
-/
TheoremDoc TextII.omegaInduction as "TextII.omegaInduction"

/--
`TextII.omegaMembersBase E z s I : TextII.EmptySpec E z → ∀ x : U, E x z → x ∈ TextII.omegaOf z s I`

`TextII.omegaMembersBase E z s I hz` は基底に使えます。`hz x` が `E x z` を否定するので、どの `x` についても含意が成り立ちます。
-/
TheoremDoc TextII.omegaMembersBase as "TextII.omegaMembersBase"

/--
`TextII.omegaMembersStep E z s I : TextII.SuccMapSpec E s → ∀ n : U, n ∈ TextII.omegaOf z s I → (∀ x : U, E x n → x ∈ TextII.omegaOf z s I) → ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I`

`TextII.omegaMembersStep E z s I hs n hn ih` が帰納段階です。古い元には `ih`、追加した元には `hn` を使います。
-/
TheoremDoc TextII.omegaMembersStep as "TextII.omegaMembersStep"

/--
`TextII.omegaMembers E z s I : TextII.IsInductiveSet z s I → TextII.EmptySpec E z → TextII.SuccMapSpec E s → ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I`

`TextII.omegaMembers E z s I hI hz hs n hn x hx` を使うと、`hn : n ∈ ω` と `hx : E x n` から `x ∈ ω` を取り出せます。
-/
TheoremDoc TextII.omegaMembers as "TextII.omegaMembers"

/--
`TextII.adjoinZeroSubset z s I A : A ⊆ TextII.positivePart z s I → TextII.adjoinZero z A ⊆ TextII.omegaOf z s I`

`TextII.adjoinZeroSubset z s I A hSub` は、正の部分の中にある `A` に 0 を補っても ω から出ないことを示します。
-/
TheoremDoc TextII.adjoinZeroSubset as "TextII.adjoinZeroSubset"

/--
`TextII.adjoinZeroInductive z s A : s z ∈ A → (∀ n ∈ A, s n ∈ A) → TextII.IsInductiveSet z s (TextII.adjoinZero z A)`

`TextII.adjoinZeroInductive z s A h1 hStep` は、`z` の後者だけを `h1` で処理し、`A` の元には `hStep` を使います。
-/
TheoremDoc TextII.adjoinZeroInductive as "TextII.adjoinZeroInductive"

/--
`TextII.positiveInductionSet z s I : TextII.IsInductiveSet z s I → ∀ A : Set U, A ⊆ TextII.positivePart z s I → s z ∈ A → (∀ n ∈ A, s n ∈ A) → A = TextII.positivePart z s I`

`TextII.positiveInductionSet z s I hI A hSub h1 hStep` は 1 からの帰納法です。`A` に 0 を補って ω に一致させ、最後に 0 を除きます。
-/
TheoremDoc TextII.positiveInductionSet as "TextII.positiveInductionSet"

/--
`TextII.natEmpty : TextII.EmptySpec TextII.natMem 0`

`TextII.natEmpty x` は `¬ (x < 0)` を意味します。所属を自然数の狭義不等号と読んだときの空性です。
-/
TheoremDoc TextII.natEmpty as "TextII.natEmpty"

/--
`TextII.natSuccessor : TextII.SuccMapSpec TextII.natMem Nat.succ`

`TextII.natSuccessor x y` は `y < Nat.succ x ↔ y < x ∨ y = x` を与えます。後者の一般論を自然数に適用するときに使います。
-/
TheoremDoc TextII.natSuccessor as "TextII.natSuccessor"

/--
`TextII.succNotZero E z s : TextII.EmptySpec E z → TextII.SuccMapSpec E s → ∀ x : U, s x ≠ z`

`TextII.succNotZero E z s hz hs x` は `s x` が `x` を含むことと `z` が空であることだけを使います。
-/
TheoremDoc TextII.succNotZero as "TextII.succNotZero"

/--
`TextII.succEqualMem E s : TextII.SuccMapSpec E s → ∀ x y : U, s x = s y → x ≠ y → E x y`

`TextII.succEqualMem E s hs x y h hne` は、`s x = s y` を使って `x` を `s y` に移し、`x = y` の可能性を除きます。
-/
TheoremDoc TextII.succEqualMem as "TextII.succEqualMem"

/--
`TextII.setSuccInjective E s : TextII.SuccMapSpec E s → (∀ x y : U, ¬ (E x y ∧ E y x)) → Function.Injective s`

`TextII.setSuccInjective E s hs hCycle h` を使うと、後者の等式 `h` から二元循環の禁止を通じて元の等式が得られます。
-/
TheoremDoc TextII.setSuccInjective as "TextII.setSuccInjective"

/--
`TextII.succInjectiveOfFoundation E s : TextII.SuccMapSpec E s → TextII.PairAxiom E → TextII.FoundationAxiom E → Function.Injective s`

`TextII.succInjectiveOfFoundation E s hs hPair hFound` は、対と正則性の仮定から二元循環を排除して後者の単射性を導きます。
-/
TheoremDoc TextII.succInjectiveOfFoundation as "TextII.succInjectiveOfFoundation"

/--
`TextII.addRecZero n : TextII.addRec n 0 = n`

`rw [TextII.addRecZero]` で、第二引数が 0 になった再帰を終えます。
-/
TheoremDoc TextII.addRecZero as "TextII.addRecZero"

/--
`TextII.addRecSucc n k : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k)`

`rw [TextII.addRecSucc]` で第二引数の後者を結果の外側に移します。小さい引数の式に帰納法の仮定を使えるようになります。
-/
TheoremDoc TextII.addRecSucc as "TextII.addRecSucc"

/--
`TextII.twoPlusTwo : TextII.addRec 2 2 = 4`

`TextII.twoPlusTwo` は後者の規則を二度、0 の規則を一度使う計算例です。
-/
TheoremDoc TextII.twoPlusTwo as "TextII.twoPlusTwo"

/--
`TextII.addRecEqZero n : TextII.addRec n 0 = n + 0`

`TextII.addRecEqZero n` は通常の加法と再帰による加法を比較する基底です。両辺が `n` に戻ります。
-/
TheoremDoc TextII.addRecEqZero as "TextII.addRecEqZero"

/--
`TextII.addRecEqStep n k : TextII.addRec n k = n + k → TextII.addRec n (Nat.succ k) = n + Nat.succ k`

`TextII.addRecEqStep n k ih` は両辺の後者を外側に出し、内側の式に `ih` を使う帰納段階です。
-/
TheoremDoc TextII.addRecEqStep as "TextII.addRecEqStep"

/--
`TextII.addRecEq n k : TextII.addRec n k = n + k`

`rw [TextII.addRecEq n k]` で第二引数に沿って定めた加法を、Lean の自然数の加法に置き換えます。
-/
TheoremDoc TextII.addRecEq as "TextII.addRecEq"

/--
`Set.mem_sInter : x ∈ ⋂₀ C ↔ ∀ J ∈ C, x ∈ J`

`Set.mem_sInter.mp hx J hJ` は共通部分から一つの集合への所属を取り出します。`apply Set.mem_sInter.mpr` で逆向きも使えます。
-/
TheoremDoc Set.mem_sInter as "Set.mem_sInter"
