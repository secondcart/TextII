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
  change E x (s (TextII.oneOf z s)) ↔ x = z ∨ x = TextII.oneOf z s
  rw [hs (TextII.oneOf z s) x]
  rw [TextII.memOne E z s hz hs x]

theorem memThree {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  change E x (s (TextII.twoOf z s)) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s
  rw [hs (TextII.twoOf z s) x]
  rw [TextII.memTwo E z s hz hs x]

theorem oneMemTwo {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  change E (TextII.oneOf z s) (s (TextII.oneOf z s))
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
  have h2 : TextII.twoOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))))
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
  change x ∈ I ∧ x ∈ K at hx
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
  exact TextII.omegaSubsetAny z s I (TextII.omegaOf z s K) hI (TextII.omegaInductive z s K)
  exact TextII.omegaSubsetAny z s K (TextII.omegaOf z s I) hK (TextII.omegaInductive z s I)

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
  have heq : TextII.omegaPredicate z s I P = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.omegaPredicate z s I P) hI (TextII.omegaPredicateSubset z s I P) (TextII.omegaPredicateInductive z s I P h0 hStep)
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
  have heq : TextII.adjoinZero z A = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.adjoinZero z A) hI (TextII.adjoinZeroSubset z s I A hSub) (TextII.adjoinZeroInductive z s A h1 hStep)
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
  classical
  by_contra hn
  have hxy : E x y := TextII.succEqualMem E s hs x y h hn
  have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (fun heq => hn heq.symm)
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
  change TextII.addRec 2 (Nat.succ (Nat.succ 0)) = 4
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]

theorem addRecEqZero (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  rw [TextII.addRecZero, Nat.add_zero]

theorem addRecEqStep (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  rw [TextII.addRecSucc, Nat.add_succ, ih]

theorem addRecEq (n k : ℕ) : TextII.addRec n k = n + k := by
  exact Nat.rec (motive := fun j => TextII.addRec n j = n + j) (TextII.addRecEqZero n) (TextII.addRecEqStep n) k

end TextII

/-- 任意の集合 x について s x が第23回の後者の条件を満たすことを表します。 -/
DefinitionDoc TextII.SuccMapSpec as "TextII.SuccMapSpec"
/-- 0の後者です。 -/
DefinitionDoc TextII.oneOf as "TextII.oneOf"
/-- 1の後者です。 -/
DefinitionDoc TextII.twoOf as "TextII.twoOf"
/-- 2の後者です。 -/
DefinitionDoc TextII.threeOf as "TextII.threeOf"
/-- 0を含み後者について閉じている集合です。 -/
DefinitionDoc TextII.IsInductiveSet as "TextII.IsInductiveSet"
/-- I の帰納的部分集合全体です。 -/
DefinitionDoc TextII.inductiveSubsets as "TextII.inductiveSubsets"
/-- 帰納的部分集合全体の共通部分です。 -/
DefinitionDoc TextII.omegaOf as "TextII.omegaOf"
/-- ω のうち述語 P を満たす元を集めた集合です。 -/
DefinitionDoc TextII.omegaPredicate as "TextII.omegaPredicate"
/-- 既存の自然数の大小関係を所属関係に見立てた教材用モデルです。 -/
DefinitionDoc TextII.natMem as "TextII.natMem"
/-- ω から0だけを除いた部分集合です。 -/
DefinitionDoc TextII.positivePart as "TextII.positivePart"
/-- A に0を追加した集合。A と一元集合の和集合です。 -/
DefinitionDoc TextII.adjoinZero as "TextII.adjoinZero"
/-- 第二引数について再帰的に定義した加法です。 -/
DefinitionDoc TextII.addRec as "TextII.addRec"
/-- 集合自身は後者に属する。 -/
TheoremDoc TextII.selfMemSucc as "TextII.selfMemSucc"
/-- 元の集合の元は後者にも属する。 -/
TheoremDoc TextII.memSuccOfMem as "TextII.memSuccOfMem"
/-- 1 の唯一の元は0。 -/
TheoremDoc TextII.memOne as "TextII.memOne"
/-- 2 の元は0と1。 -/
TheoremDoc TextII.memTwo as "TextII.memTwo"
/-- 演習25.1(1)：3 の元は0、1、2。 -/
TheoremDoc TextII.memThree as "TextII.memThree"
/-- 演習25.1(2)-A：1 は2の元。 -/
TheoremDoc TextII.oneMemTwo as "TextII.oneMemTwo"
/-- 演習25.1(2)-B：1 は2の部分集合。 -/
TheoremDoc TextII.oneSubsetTwo as "TextII.oneSubsetTwo"
/-- 帰納的集合は1と2を含む。 -/
TheoremDoc TextII.firstTwoMem as "TextII.firstTwoMem"
/-- 3 は0、1、2のどれでもない。 -/
TheoremDoc TextII.threeNotMember as "TextII.threeNotMember"
/-- 演習25.1(3)：0、1、2だけの集合は帰納的でない。 -/
TheoremDoc TextII.firstThreeNotInductive as "TextII.firstThreeNotInductive"
/-- 出発点 I 自身も候補に含まれる。 -/
TheoremDoc TextII.inductiveCandidate as "TextII.inductiveCandidate"
/-- 共通部分 ω への所属条件。 -/
TheoremDoc TextII.memOmega as "TextII.memOmega"
/-- ω は0を含む。 -/
TheoremDoc TextII.omegaZero as "TextII.omegaZero"
/-- ω は後者について閉じている。 -/
TheoremDoc TextII.omegaSucc as "TextII.omegaSucc"
/-- ω 自身は帰納的集合。 -/
TheoremDoc TextII.omegaInductive as "TextII.omegaInductive"
/-- ω は出発点 I の部分集合。 -/
TheoremDoc TextII.omegaSubsetI as "TextII.omegaSubsetI"
/-- 帰納的集合の共通部分も帰納的。 -/
TheoremDoc TextII.interInductive as "TextII.interInductive"
/-- 共通部分は左側の集合の部分集合。 -/
TheoremDoc TextII.natInterSubset as "TextII.natInterSubset"
/-- ω は任意の帰納的集合の部分集合。 -/
TheoremDoc TextII.omegaSubsetAny as "TextII.omegaSubsetAny"
/-- ω は最初の帰納的集合の選び方に依存しない。 -/
TheoremDoc TextII.omegaIndependent as "TextII.omegaIndependent"
/-- 最小性から集合の形の数学的帰納法。 -/
TheoremDoc TextII.omegaInductionSet as "TextII.omegaInductionSet"
/-- 性質 P を満たす ω の元を集める。 -/
TheoremDoc TextII.omegaPredicateSubset as "TextII.omegaPredicateSubset"
/-- 基底段階と帰納段階から帰納的集合を作る。 -/
TheoremDoc TextII.omegaPredicateInductive as "TextII.omegaPredicateInductive"
/-- 数学的帰納法を最小性から導く。 -/
TheoremDoc TextII.omegaInduction as "TextII.omegaInduction"
/-- 演習25.1(4)準備：0 の元はすべて ω に属する。 -/
TheoremDoc TextII.omegaMembersBase as "TextII.omegaMembersBase"
/-- 演習25.1(4)準備：後者の元も ω に属する。 -/
TheoremDoc TextII.omegaMembersStep as "TextII.omegaMembersStep"
/-- 演習25.1(4)：自然数の元は自然数。 -/
TheoremDoc TextII.omegaMembers as "TextII.omegaMembers"
/-- 1からの帰納法：0を追加しても ω の部分集合。 -/
TheoremDoc TextII.adjoinZeroSubset as "TextII.adjoinZeroSubset"
/-- 1からの帰納法：0を追加した集合は帰納的。 -/
TheoremDoc TextII.adjoinZeroInductive as "TextII.adjoinZeroInductive"
/-- 演習25.1(5)：1から始まる数学的帰納法。 -/
TheoremDoc TextII.positiveInductionSet as "TextII.positiveInductionSet"
/-- 教材用モデル：0には元がない。 -/
TheoremDoc TextII.natEmpty as "TextII.natEmpty"
/-- 教材用モデル：後者の所属条件。 -/
TheoremDoc TextII.natSuccessor as "TextII.natSuccessor"
/-- Peanoの性質：後者は0にならない。 -/
TheoremDoc TextII.succNotZero as "TextII.succNotZero"
/-- 後者が等しく元が異なるなら所属が成立する。 -/
TheoremDoc TextII.succEqualMem as "TextII.succEqualMem"
/-- Peanoの性質：後者写像は単射。 -/
TheoremDoc TextII.setSuccInjective as "TextII.setSuccInjective"
/-- 正則性公理から後者の単射性を得る。 -/
TheoremDoc TextII.succInjectiveOfFoundation as "TextII.succInjectiveOfFoundation"
/-- 再帰による加法：0を加える。 -/
TheoremDoc TextII.addRecZero as "TextII.addRecZero"
/-- 再帰による加法：後者を加える。 -/
TheoremDoc TextII.addRecSucc as "TextII.addRecSucc"
/-- 演習25.1(6)：再帰規則だけで2+2=4。 -/
TheoremDoc TextII.twoPlusTwo as "TextII.twoPlusTwo"
/-- 自作の加法と通常の加法：基底段階。 -/
TheoremDoc TextII.addRecEqZero as "TextII.addRecEqZero"
/-- 自作の加法と通常の加法：帰納段階。 -/
TheoremDoc TextII.addRecEqStep as "TextII.addRecEqStep"
/-- 総仕上げ：自作の加法は通常の加法と一致する。 -/
TheoremDoc TextII.addRecEq as "TextII.addRecEq"
/-- 集合族の共通部分への所属は、その族のすべての集合への所属と同値です。 -/
TheoremDoc Set.mem_sInter as "Set.mem_sInter"
