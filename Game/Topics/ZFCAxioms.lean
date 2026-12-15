import Game.Topics.NaiveSetTheory

open Set

namespace TextII
set_option autoImplicit false

def Extensional {U : Type*} (E : U → U → Prop) : Prop :=
  ∀ A B : U, (∀ x : U, E x A ↔ E x B) → A = B
def PairAxiom {U : Type*} (E : U → U → Prop) : Prop :=
  ∀ a b : U, ∃ C : U, ∀ x : U, E x C ↔ x = a ∨ x = b
def UnionAxiom {U : Type*} (E : U → U → Prop) : Prop :=
  ∀ A : U, ∃ B : U, ∀ x : U, E x B ↔ ∃ C : U, E C A ∧ E x C
def PowerAxiom {U : Type*} (E : U → U → Prop) : Prop :=
  ∀ A : U, ∃ P : U, ∀ B : U, E B P ↔ TextII.ObjectSubset E B A
def FoundationAxiom {U : Type*} (E : U → U → Prop) : Prop :=
  ∀ A : U, (∃ x : U, E x A) → ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A
def EmptySpec {U : Type*} (E : U → U → Prop) (A : U) : Prop :=
  ∀ x : U, ¬ E x A
def SeparationFor {U : Type*} (E : U → U → Prop) (P : U → Prop) : Prop :=
  ∀ A : U, ∃ B : U, ∀ x : U, E x B ↔ E x A ∧ P x
def ReplacementFor {U : Type*} (E : U → U → Prop) (F : U → U → Prop) : Prop :=
  ∀ A : U, (∀ x : U, E x A → ∃! y : U, F x y) →
    ∃ B : U, ∀ y : U, E y B ↔ ∃ x : U, E x A ∧ F x y
def SuccessorSpec {U : Type*} (E : U → U → Prop) (x s : U) : Prop :=
  ∀ y : U, E y s ↔ E y x ∨ y = x
def InfinityAxiom {U : Type*} (E : U → U → Prop) : Prop :=
  ∃ I e : U, TextII.EmptySpec E e ∧ E e I ∧
    ∀ x : U, E x I → ∃ s : U, E s I ∧ TextII.SuccessorSpec E x s
noncomputable def chooseOne {α : Type*} (h : Nonempty α) : α :=
  Classical.choice h

theorem equalOfSameMembers {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (h : ∀ x : U, E x A ↔ E x B) : A = B := by
  exact hExt A B h

theorem emptyUnique {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (hA : TextII.EmptySpec E A) (hB : TextII.EmptySpec E B) : A = B := by
  apply hExt A B
  intro x
  constructor
  intro hx
  exact False.elim (hA x hx)
  intro hx
  exact False.elim (hB x hx)

theorem pairMembers {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a b : U) : ∃ C : U, E a C ∧ E b C := by
  rcases hPair a b with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  constructor
  exact (hC a).mpr (Or.inl rfl)
  exact (hC b).mpr (Or.inr rfl)

theorem singletonExists {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  rcases hPair a a with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x
  constructor
  intro hx
  rcases (hC x).mp hx with ha | ha
  exact ha
  exact ha
  intro hx
  exact (hC x).mpr (Or.inl hx)

theorem binaryUnionForward {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x S) : E x A ∨ E x B := by
  rcases (hS x).mp hx with ⟨D, hDC, hxD⟩
  rcases (hC D).mp hDC with hDA | hDB
  left
  rw [hDA] at hxD
  exact hxD
  right
  rw [hDB] at hxD
  exact hxD

theorem binaryUnionBackward {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x A ∨ E x B) : E x S := by
  apply (hS x).mpr
  rcases hx with hxA | hxB
  refine ⟨A, ?_, hxA⟩
  exact (hC A).mpr (Or.inl rfl)
  refine ⟨B, ?_, hxB⟩
  exact (hC B).mpr (Or.inr rfl)

theorem binaryUnionExists {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hUnion : TextII.UnionAxiom E) (A B : U) : ∃ S : U, ∀ x : U, E x S ↔ E x A ∨ E x B := by
  rcases hPair A B with ⟨C, hC⟩
  rcases hUnion C with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  intro x
  constructor
  intro hx
  exact TextII.binaryUnionForward E A B C S x hC hS hx
  intro hx
  exact TextII.binaryUnionBackward E A B C S x hC hS hx

theorem objectSubsetRefl {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  intro x hx
  exact hx

theorem selfInPower {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  rcases hPower A with ⟨P, hP⟩
  refine ⟨P, hP, ?_⟩
  apply (hP A).mpr
  exact TextII.objectSubsetRefl E A

theorem typedSeparation {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  refine ⟨TextII.restrictSet A P, ?_⟩
  intro x
  rfl

theorem separationSubset {U : Type*} (E : U → U → Prop) (P : U → Prop) (A : U) (hSep : TextII.SeparationFor E P) : ∃ B : U, TextII.ObjectSubset E B A ∧ (∀ x : U, E x B ↔ E x A ∧ P x) := by
  rcases hSep A with ⟨B, hB⟩
  refine ⟨B, ?_, hB⟩
  intro x hx
  exact ((hB x).mp hx).1

theorem separationRussell {U : Type*} (E : U → U → Prop) (hSep : TextII.SeparationFor E (fun x => ¬ E x x)) (A : U) : ∃ R : U, TextII.ObjectSubset E R A ∧ ¬ E R A := by
  rcases hSep A with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  exact TextII.boundedRussellBoth E A R hR

theorem interExists {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ E x B := by
  exact hSep A

theorem diffExists {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => ¬ E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ ¬ E x B := by
  exact hSep A

theorem emptyExistsFromSeparation {U : Type*} (E : U → U → Prop) (A : U) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hSep A with ⟨e, he⟩
  refine ⟨e, ?_⟩
  intro x hx
  have hn : x ≠ x := ((he x).mp hx).2
  exact hn rfl

theorem identityUnique {U : Type*} (x : U) : ∃! y : U, y = x := by
  refine ⟨x, rfl, ?_⟩
  intro y hy
  exact hy

theorem identityUniqueOn {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  intro x hx
  exact TextII.identityUnique x

theorem identityReplacement {U : Type*} (E : U → U → Prop) (hRep : TextII.ReplacementFor E (fun x y => y = x)) (A : U) : ∃ B : U, ∀ y : U, E y B ↔ E y A := by
  have h : ∀ x : U, E x A → ∃! y : U, y = x := TextII.identityUniqueOn E A
  rcases hRep A h with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  intro y
  constructor
  intro hy
  rcases (hB y).mp hy with ⟨x, hx, hyx⟩
  rw [hyx]
  exact hx
  intro hy
  exact (hB y).mpr ⟨y, hy, rfl⟩

theorem successorSelfMem {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  apply (hs x).mpr
  right
  rfl

theorem infinityGivesEmpty {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  exact ⟨e, he⟩

theorem infinityFirstSuccessor {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  rcases hStep e heI with ⟨s, hsI, hs⟩
  exact ⟨I, e, s, he, heI, hsI, hs⟩

theorem emptyViaInfinitySeparation {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  exact TextII.emptyExistsFromSeparation E I hSep

theorem emptyExistsUnique {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩
  refine ⟨e, he, ?_⟩
  intro b hb
  exact TextII.emptyUnique E hExt b e hb he

theorem foundationWitness {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) : ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A := by
  exact hFound A hA

theorem noSelfMembership {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x : U) : ¬ E x x := by
  intro hxx
  rcases TextII.singletonExists E hPair x with ⟨C, hC⟩
  have hxC : E x C := (hC x).mpr rfl
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  have hzx : z = x := (hC z).mp hzC
  subst z
  exact hz x hxx hxC

theorem noTwoCycle {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  intro h
  rcases h with ⟨hxy, hyx⟩
  rcases hPair x y with ⟨C, hC⟩
  have hxC : E x C := (hC x).mpr (Or.inl rfl)
  have hyC : E y C := (hC y).mpr (Or.inr rfl)
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  rcases (hC z).mp hzC with hzx | hzy
  subst z
  exact hz y hyx hyC
  subst z
  exact hz x hxy hxC

theorem noTwoCycleExists {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  intro h
  rcases h with ⟨x, y, hxy⟩
  exact TextII.noTwoCycle E hPair hFound x y hxy

theorem foundationNoInternalPred {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) (hPred : ∀ x : U, E x A → ∃ y : U, E y A ∧ E y x) : False := by
  rcases hFound A hA with ⟨x, hxA, hx⟩
  rcases hPred x hxA with ⟨y, hyA, hyx⟩
  exact hx y hyx hyA

theorem descendingRangePred {U : Type*} (E : U → U → Prop) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (X : U) (hX : ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := by
  intro x hx
  rcases (hX x).mp hx with ⟨n, hn⟩
  refine ⟨s (n + 1), ?_, ?_⟩
  exact (hX (s (n + 1))).mpr ⟨n + 1, rfl⟩
  rw [hn]
  exact hStep n

theorem noDescendingWithRange {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (hRange : ∃ X : U, ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : False := by
  rcases hRange with ⟨X, hX⟩
  have hs0 : E (s 0) X := (hX (s 0)).mpr ⟨0, rfl⟩
  have hp : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := TextII.descendingRangePred E s hStep X hX
  exact TextII.foundationNoInternalPred E hFound X ⟨s 0, hs0⟩ hp

theorem chooseAll {ι : Type*} (B : ι → Type*) (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  refine ⟨?_⟩
  intro i
  exact TextII.chooseOne (h i)

theorem explicitChoice : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  refine ⟨fun n => n, ?_⟩
  intro n
  exact Or.inl rfl

end TextII

/-- 外延性に相当する条件。同じ元を持つ対象は等しいと仮定します。 -/
DefinitionDoc TextII.Extensional as "TextII.Extensional"
/-- 対の公理に相当する条件。二つの対象をちょうど元に持つ対象の存在を保証します。 -/
DefinitionDoc TextII.PairAxiom as "TextII.PairAxiom"
/-- 和集合公理に相当する条件。集合族の元のいずれかに属する対象を集めます。 -/
DefinitionDoc TextII.UnionAxiom as "TextII.UnionAxiom"
/-- 冪集合公理に相当する条件。A の部分集合に相当する対象を元として集めます。 -/
DefinitionDoc TextII.PowerAxiom as "TextII.PowerAxiom"
/-- 正則性公理に相当する条件。非空の A に、A と共通の元を持たない元が存在します。 -/
DefinitionDoc TextII.FoundationAxiom as "TextII.FoundationAxiom"
/-- 元を持たないという条件です。存在を主張する定義ではありません。 -/
DefinitionDoc TextII.EmptySpec as "TextII.EmptySpec"
/-- 一つの述語 P に対する分出の条件。ZFC の一階の公理図式そのものではありません。 -/
DefinitionDoc TextII.SeparationFor as "TextII.SeparationFor"
/-- 一つの対応条件 F に対する置換の条件。入力ごとに出力が一意に存在するとき、その値全体の存在を保証します。 -/
DefinitionDoc TextII.ReplacementFor as "TextII.ReplacementFor"
/-- 集合論的後者 x ∪ 一元集合 x の所属条件です。 -/
DefinitionDoc TextII.SuccessorSpec as "TextII.SuccessorSpec"
/-- 空集合を元として含み、後者について閉じた対象が存在するという条件です。 -/
DefinitionDoc TextII.InfinityAxiom as "TextII.InfinityAxiom"
/-- Lean の Classical.choice を用いて、非空型から元を一つ選ぶ学習用の関数です。 -/
DefinitionDoc TextII.chooseOne as "TextII.chooseOne"
/-- 外延性公理を適用する。 -/
TheoremDoc TextII.equalOfSameMembers as "TextII.equalOfSameMembers"
/-- 外延性から空集合の一意性。 -/
TheoremDoc TextII.emptyUnique as "TextII.emptyUnique"
/-- 対の公理：二つの元を集める。 -/
TheoremDoc TextII.pairMembers as "TextII.pairMembers"
/-- 対の公理から一元集合の存在。 -/
TheoremDoc TextII.singletonExists as "TextII.singletonExists"
/-- 二つの集合の和：所属の順方向。 -/
TheoremDoc TextII.binaryUnionForward as "TextII.binaryUnionForward"
/-- 二つの集合の和：所属の逆方向。 -/
TheoremDoc TextII.binaryUnionBackward as "TextII.binaryUnionBackward"
/-- 対と和集合の公理から二集合の和の存在。 -/
TheoremDoc TextII.binaryUnionExists as "TextII.binaryUnionExists"
/-- 抽象的な部分集合の反射性。 -/
TheoremDoc TextII.objectSubsetRefl as "TextII.objectSubsetRefl"
/-- 冪集合公理：集合自身は冪集合の元。 -/
TheoremDoc TextII.selfInPower as "TextII.selfInPower"
/-- 型付き集合における分出。 -/
TheoremDoc TextII.typedSeparation as "TextII.typedSeparation"
/-- 分出で作られた対象は出発点の部分集合。 -/
TheoremDoc TextII.separationSubset as "TextII.separationSubset"
/-- 演習23.1(1)：分出と無制限な内包の違い。 -/
TheoremDoc TextII.separationRussell as "TextII.separationRussell"
/-- 演習23.1(2)-A：共通部分の存在。 -/
TheoremDoc TextII.interExists as "TextII.interExists"
/-- 演習23.1(2)-B：差集合の存在。 -/
TheoremDoc TextII.diffExists as "TextII.diffExists"
/-- 分出から空集合の存在。 -/
TheoremDoc TextII.emptyExistsFromSeparation as "TextII.emptyExistsFromSeparation"
/-- 置換の準備：恒等対応の一意存在。 -/
TheoremDoc TextII.identityUnique as "TextII.identityUnique"
/-- 置換の準備：各入力で一意に定まる。 -/
TheoremDoc TextII.identityUniqueOn as "TextII.identityUniqueOn"
/-- 置換公理図式：恒等対応の値全体。 -/
TheoremDoc TextII.identityReplacement as "TextII.identityReplacement"
/-- 集合論的後者：元の集合自身が属する。 -/
TheoremDoc TextII.successorSelfMem as "TextII.successorSelfMem"
/-- 無限公理から空集合の存在。 -/
TheoremDoc TextII.infinityGivesEmpty as "TextII.infinityGivesEmpty"
/-- 無限公理：後者について閉じていること。 -/
TheoremDoc TextII.infinityFirstSuccessor as "TextII.infinityFirstSuccessor"
/-- 無限と分出から空集合を得る。 -/
TheoremDoc TextII.emptyViaInfinitySeparation as "TextII.emptyViaInfinitySeparation"
/-- 補充演習：空集合の一意存在。 -/
TheoremDoc TextII.emptyExistsUnique as "TextII.emptyExistsUnique"
/-- 正則性公理：共通の元を持たない元。 -/
TheoremDoc TextII.foundationWitness as "TextII.foundationWitness"
/-- 対と正則性から自己所属の不存在。 -/
TheoremDoc TextII.noSelfMembership as "TextII.noSelfMembership"
/-- 演習23.1(3)：二つの集合の所属循環は存在しない。 -/
TheoremDoc TextII.noTwoCycle as "TextII.noTwoCycle"
/-- 二元循環を持つ対象の不存在。 -/
TheoremDoc TextII.noTwoCycleExists as "TextII.noTwoCycleExists"
/-- 正則性：すべての元に内部の先行元があることは不可能。 -/
TheoremDoc TextII.foundationNoInternalPred as "TextII.foundationNoInternalPred"
/-- 無限降下：列の値全体の内部に先行元が存在する。 -/
TheoremDoc TextII.descendingRangePred as "TextII.descendingRangePred"
/-- 発展：値全体の存在を仮定した無限降下の排除。 -/
TheoremDoc TextII.noDescendingWithRange as "TextII.noDescendingWithRange"
/-- 選択の原理：非空型の族から同時に選ぶ。 -/
TheoremDoc TextII.chooseAll as "TextII.chooseAll"
/-- 明示的な規則による選択。 -/
TheoremDoc TextII.explicitChoice as "TextII.explicitChoice"
