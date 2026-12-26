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
  rcases (hC x).mp hx with h1 | h2
  exact h1
  exact h2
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
  rcases hInf with ⟨I, -⟩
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
  rw [hzx] at hz
  exact hz x hxx hxC

theorem noTwoCycle {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  intro h
  rcases h with ⟨hxy, hyx⟩
  rcases hPair x y with ⟨C, hC⟩
  have hxC : E x C := (hC x).mpr (Or.inl rfl)
  have hyC : E y C := (hC y).mpr (Or.inr rfl)
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  rcases (hC z).mp hzC with hzx | hzy
  rw [hzx] at hz
  exact hz y hyx hyC
  rw [hzy] at hz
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
  refine ⟨id, ?_⟩
  intro n
  exact Or.inl rfl

end TextII

/--
`TextII.Extensional E = (∀ A B, (∀ x, E x A ↔ E x B) → A = B)`

外延性は所属条件から対象の等号を導きます。`hExt : TextII.Extensional E` のとき、`apply hExt A B` で、任意の `x` についての同値が残ります。
-/
DefinitionDoc TextII.Extensional as "TextII.Extensional"

/--
`TextII.PairAxiom E = (∀ a b, ∃ C, ∀ x, E x C ↔ x = a ∨ x = b)`

`hPair a b` から対 `C` とその所属条件 `hC` を取り出します。`(hC x).mp` は所属を二つの等式の選言に変え、`(hC x).mpr` はその逆に使えます。
-/
DefinitionDoc TextII.PairAxiom as "TextII.PairAxiom"

/--
`TextII.UnionAxiom E = (∀ A, ∃ B, ∀ x, E x B ↔ ∃ C, E C A ∧ E x C)`

`hUnion A` が与える `B` は `⋃ A` に当たります。`x` の所属を示すには、`A` の中から `x` を含む集合 `C` を一つ挙げます。
-/
DefinitionDoc TextII.UnionAxiom as "TextII.UnionAxiom"

/--
`TextII.PowerAxiom E = (∀ A, ∃ P, ∀ B, E B P ↔ TextII.ObjectSubset E B A)`

`hPower A` から冪集合 `P` と同値 `hP` を得ます。`(hP B).mpr` で `B` の `P` への所属を、`B` から `A` への包含に帰着できます。
-/
DefinitionDoc TextII.PowerAxiom as "TextII.PowerAxiom"

/--
`TextII.FoundationAxiom E = (∀ A, (∃ x, E x A) → ∃ x, E x A ∧ ∀ y, E y x → ¬ E y A)`

正則性を使うには `hA : ∃ x, E x A` が要ります。`hFound A hA` が与える元 `x` は `A` と共通の元を持ちません。`x` 自身が空である必要はありません。
-/
DefinitionDoc TextII.FoundationAxiom as "TextII.FoundationAxiom"

/--
`TextII.EmptySpec E A = (∀ x, ¬ E x A)`

`A` が空であるという条件です。`hA : TextII.EmptySpec E A` と `hx : E x A` がそろえば、`hA x hx` で矛盾します。空の対象の存在は別に示します。
-/
DefinitionDoc TextII.EmptySpec as "TextII.EmptySpec"

/--
`TextII.SeparationFor E P = (∀ A, ∃ B, ∀ x, E x B ↔ E x A ∧ P x)`

`hSep A` で `A` の元から `P` を満たすものを集めます。一階の分出公理図式に対応する考え方を、ここでは一つの述語 `P : U → Prop` に対する仮定として表します。
-/
DefinitionDoc TextII.SeparationFor as "TextII.SeparationFor"

/--
`TextII.ReplacementFor E F = (∀ A, (∀ x, E x A → ∃! y, F x y) → ∃ B, ∀ y, E y B ↔ ∃ x, E x A ∧ F x y)`

`A` の各元に値が一意に存在することを `h` で示すと、`hRep A h` から値全体 `B` が得られます。ここでは置換公理図式の考え方を一つの関係 `F` で表します。
-/
DefinitionDoc TextII.ReplacementFor as "TextII.ReplacementFor"

/--
`TextII.SuccessorSpec E x s = (∀ y, E y s ↔ E y x ∨ y = x)`

`s` が `x ∪ {x}` に当たる条件です。`(hs y).mpr` を使うと、元からあった `y` と、加えた `x` のどちらに当たるかを選べます。
-/
DefinitionDoc TextII.SuccessorSpec as "TextII.SuccessorSpec"

/--
`TextII.InfinityAxiom E = (∃ I e, TextII.EmptySpec E e ∧ E e I ∧ ∀ x, E x I → ∃ s, E s I ∧ TextII.SuccessorSpec E x s)`

`rcases hInf with ⟨I, e, he, heI, hStep⟩` と分けます。`I` は空集合 `e` を含み、`hStep x hx` は `x` の後者も `I` に取れることを表します。`I` の最小性は仮定しません。
-/
DefinitionDoc TextII.InfinityAxiom as "TextII.InfinityAxiom"

/--
`TextII.chooseOne h = Classical.choice h`

`h : Nonempty α` を渡すと、`TextII.chooseOne h : α` が得られます。これはどの元を返すかを計算で指定せずに、非空の証明から元を選ぶ操作です。
-/
DefinitionDoc TextII.chooseOne as "TextII.chooseOne"

/--
`TextII.equalOfSameMembers E : TextII.Extensional E → ∀ A B, (∀ x, E x A ↔ E x B) → A = B`

`TextII.equalOfSameMembers E hExt A B h` は、`h` が述べる所属条件の一致を、外延性 `hExt` で対象そのものの等号に変えます。
-/
TheoremDoc TextII.equalOfSameMembers as "TextII.equalOfSameMembers"

/--
`TextII.emptyUnique E : TextII.Extensional E → ∀ A B, TextII.EmptySpec E A → TextII.EmptySpec E B → A = B`

空の候補 `A` と `B` があれば、`TextII.emptyUnique E hExt A B hA hB` で一致を示せます。`∃!` の一意性の部分では、比較する候補の順に注意します。
-/
TheoremDoc TextII.emptyUnique as "TextII.emptyUnique"

/--
`TextII.pairMembers E : TextII.PairAxiom E → ∀ a b, ∃ C, E a C ∧ E b C`

`TextII.pairMembers E hPair a b` は、二つの対象がともに入る集合を与えます。ほかの元が入らないことまで使う場合は `hPair a b` の同値を使います。
-/
TheoremDoc TextII.pairMembers as "TextII.pairMembers"

/--
`TextII.singletonExists E : TextII.PairAxiom E → ∀ a, ∃ C, ∀ x, E x C ↔ x = a`

`TextII.singletonExists E hPair a` から一点集合 `C` と同値 `hC` を取り出すと、`(hC x).mp hx` によって任意の元 `x` を `a` と同一視できます。
-/
TheoremDoc TextII.singletonExists as "TextII.singletonExists"

/--
`TextII.binaryUnionForward E A B C S x : (∀ z, E z C ↔ z = A ∨ z = B) → (∀ z, E z S ↔ ∃ D, E D C ∧ E z D) → E x S → E x A ∨ E x B`

`C` は対、`S` はその和集合です。`TextII.binaryUnionForward E A B C S x hC hS hx` で `x` の所属先を二つの候補に絞れます。
-/
TheoremDoc TextII.binaryUnionForward as "TextII.binaryUnionForward"

/--
`TextII.binaryUnionBackward E A B C S x : (∀ z, E z C ↔ z = A ∨ z = B) → (∀ z, E z S ↔ ∃ D, E D C ∧ E z D) → (E x A ∨ E x B) → E x S`

`apply TextII.binaryUnionBackward E A B C S x hC hS` で、`S` への所属を `A` または `B` への所属に帰着させます。
-/
TheoremDoc TextII.binaryUnionBackward as "TextII.binaryUnionBackward"

/--
`TextII.binaryUnionExists E : TextII.PairAxiom E → TextII.UnionAxiom E → ∀ A B, ∃ S, ∀ x, E x S ↔ E x A ∨ E x B`

`TextII.binaryUnionExists E hPair hUnion A B` から二集合の和とその所属条件を取り出します。対とその和集合を自分で指定する必要はありません。
-/
TheoremDoc TextII.binaryUnionExists as "TextII.binaryUnionExists"

/--
`TextII.objectSubsetRefl E A : TextII.ObjectSubset E A A`

`TextII.objectSubsetRefl E A` は、任意の `x` について `E x A → E x A` を与えます。`A` が自分の元になるという主張は含みません。
-/
TheoremDoc TextII.objectSubsetRefl as "TextII.objectSubsetRefl"

/--
`TextII.selfInPower E : TextII.PowerAxiom E → ∀ A, ∃ P, (∀ B, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P`

`TextII.selfInPower E hPower A` を `⟨P, hP, hA⟩` と分ければ、`hP` は冪集合の所属条件、`hA` はその特別な場合 `E A P` です。
-/
TheoremDoc TextII.selfInPower as "TextII.selfInPower"

/--
`TextII.typedSeparation A P : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x`

`A : Set α` と `P : α → Prop` があれば `TextII.typedSeparation A P` を使えます。`TextII.restrictSet A P` 自身が条件を満たすので、抽象的な分出の仮定は要りません。
-/
TheoremDoc TextII.typedSeparation as "TextII.typedSeparation"

/--
`TextII.separationSubset E P A : TextII.SeparationFor E P → ∃ B, TextII.ObjectSubset E B A ∧ (∀ x, E x B ↔ E x A ∧ P x)`

`TextII.separationSubset E P A hSep` が与える `B` について、包含の証明で `A` への所属を取り出し、同値の順方向で条件 `P` も取り出せます。
-/
TheoremDoc TextII.separationSubset as "TextII.separationSubset"

/--
`TextII.separationRussell E : TextII.SeparationFor E (fun x => ¬ E x x) → ∀ A, ∃ R, TextII.ObjectSubset E R A ∧ ¬ E R A`

`TextII.separationRussell E hSep A` で `A` に含まれ、しかも `A` の元ではない対象を得ます。分出が対象の存在を、Russell の議論が非所属を保証します。
-/
TheoremDoc TextII.separationRussell as "TextII.separationRussell"

/--
`TextII.interExists E A B : TextII.SeparationFor E (fun x => E x B) → ∃ C, ∀ x, E x C ↔ E x A ∧ E x B`

`TextII.interExists E A B hSep` は、範囲に `A`、条件に `B` への所属を使って、共通部分とその所属条件を返します。
-/
TheoremDoc TextII.interExists as "TextII.interExists"

/--
`TextII.diffExists E A B : TextII.SeparationFor E (fun x => ¬ E x B) → ∃ C, ∀ x, E x C ↔ E x A ∧ ¬ E x B`

`TextII.diffExists E A B hSep` で差集合を得ます。所属から取り出す二つ目の条件は、`B` への所属の否定です。
-/
TheoremDoc TextII.diffExists as "TextII.diffExists"

/--
`TextII.emptyExistsFromSeparation E A : TextII.SeparationFor E (fun x => x ≠ x) → ∃ e, TextII.EmptySpec E e`

`TextII.emptyExistsFromSeparation E A hSep` の `A` は分出の範囲です。`A` に元があるという仮定は要りません。どの `x` も `x ≠ x` を満たせないためです。
-/
TheoremDoc TextII.emptyExistsFromSeparation as "TextII.emptyExistsFromSeparation"

/--
`TextII.identityUnique x : ∃! y, y = x`

`TextII.identityUnique x` で恒等対応の値の存在と一意性を同時に示せます。別の候補 `y` に課した条件がそのまま一意性の証明です。
-/
TheoremDoc TextII.identityUnique as "TextII.identityUnique"

/--
`TextII.identityUniqueOn E A : ∀ x, E x A → ∃! y, y = x`

`TextII.identityUniqueOn E A` を恒等対応の置換に渡せます。`A` の元ごとの一意存在を要求する位置に使います。
-/
TheoremDoc TextII.identityUniqueOn as "TextII.identityUniqueOn"

/--
`TextII.identityReplacement E : TextII.ReplacementFor E (fun x y => y = x) → ∀ A, ∃ B, ∀ y, E y B ↔ E y A`

`TextII.identityReplacement E hRep A` は恒等対応の値全体を与えます。さらに外延性があれば、得られた同値から `B = A` と結論できます。
-/
TheoremDoc TextII.identityReplacement as "TextII.identityReplacement"

/--
`TextII.successorSelfMem E x s : TextII.SuccessorSpec E x s → E x s`

`TextII.successorSelfMem E x s hs` は、後者を作るときに新たに候補に加えた `x` 自身が `s` の元であることを示します。
-/
TheoremDoc TextII.successorSelfMem as "TextII.successorSelfMem"

/--
`TextII.infinityGivesEmpty E : TextII.InfinityAxiom E → ∃ e, TextII.EmptySpec E e`

`TextII.infinityGivesEmpty E hInf` は無限公理の仮定に含まれる空集合と、元を持たないことの証明を取り出します。
-/
TheoremDoc TextII.infinityGivesEmpty as "TextII.infinityGivesEmpty"

/--
`TextII.infinityFirstSuccessor E : TextII.InfinityAxiom E → ∃ I e s, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s`

`TextII.infinityFirstSuccessor E hInf` から、同じ `I` に属する空集合 `e` とその後者 `s` を得ます。`s` の所属条件には `e` の空性を使えます。
-/
TheoremDoc TextII.infinityFirstSuccessor as "TextII.infinityFirstSuccessor"

/--
`TextII.emptyViaInfinitySeparation E : TextII.InfinityAxiom E → TextII.SeparationFor E (fun x => x ≠ x) → ∃ e, TextII.EmptySpec E e`

`TextII.emptyViaInfinitySeparation E hInf hSep` は無限公理から範囲を一つ取り、その中で分出します。出発点を与える役割と、空の対象を作る役割を分けています。
-/
TheoremDoc TextII.emptyViaInfinitySeparation as "TextII.emptyViaInfinitySeparation"

/--
`TextII.emptyExistsUnique E : TextII.Extensional E → TextII.InfinityAxiom E → TextII.SeparationFor E (fun x => x ≠ x) → ∃! e, TextII.EmptySpec E e`

`TextII.emptyExistsUnique E hExt hInf hSep` を使うと存在と一意性をまとめて得られます。二つの空の対象の一致に使う仮定は外延性です。
-/
TheoremDoc TextII.emptyExistsUnique as "TextII.emptyExistsUnique"

/--
`TextII.foundationWitness E : TextII.FoundationAxiom E → ∀ A, (∃ x, E x A) → ∃ x, E x A ∧ ∀ y, E y x → ¬ E y A`

`TextII.foundationWitness E hFound A hA` で、非空の `A` から `A` と共通の元を持たない元を取り出します。正則性を使う前に `hA` を用意します。
-/
TheoremDoc TextII.foundationWitness as "TextII.foundationWitness"

/--
`TextII.noSelfMembership E : TextII.PairAxiom E → TextII.FoundationAxiom E → ∀ x, ¬ E x x`

`TextII.noSelfMembership E hPair hFound x` を自己所属の証明に適用すると矛盾します。正則性を使う集合は `x` の一点集合です。
-/
TheoremDoc TextII.noSelfMembership as "TextII.noSelfMembership"

/--
`TextII.noTwoCycle E : TextII.PairAxiom E → TextII.FoundationAxiom E → ∀ x y, ¬ (E x y ∧ E y x)`

`TextII.noTwoCycle E hPair hFound x y` に二方向の所属を組で渡します。`x ≠ y` を別に証明する必要はありません。
-/
TheoremDoc TextII.noTwoCycle as "TextII.noTwoCycle"

/--
`TextII.noTwoCycleExists E : TextII.PairAxiom E → TextII.FoundationAxiom E → ¬ ∃ x y, E x y ∧ E y x`

`TextII.noTwoCycleExists E hPair hFound` は、互いに相手に属する組の存在を否定します。存在の証明を受け取ったら、その組に `TextII.noTwoCycle` を適用できます。
-/
TheoremDoc TextII.noTwoCycleExists as "TextII.noTwoCycleExists"

/--
`TextII.foundationNoInternalPred E : TextII.FoundationAxiom E → ∀ A, (∃ x, E x A) → (∀ x, E x A → ∃ y, E y A ∧ E y x) → False`

`TextII.foundationNoInternalPred E hFound A hA hPred` には、非空の証明と、どの元からも `A` の中で所属を一段下れるという証明を渡します。
-/
TheoremDoc TextII.foundationNoInternalPred as "TextII.foundationNoInternalPred"

/--
`TextII.descendingRangePred E s : (∀ n, E (s (n + 1)) (s n)) → ∀ X, (∀ z, E z X ↔ ∃ n, z = s n) → ∀ x, E x X → ∃ y, E y X ∧ E y x`

`TextII.descendingRangePred E s hStep X hX` は、列の値全体 `X` の各元に、同じ `X` に属する先行元を与えます。ある番号での表示が一つ分かれば十分です。
-/
TheoremDoc TextII.descendingRangePred as "TextII.descendingRangePred"

/--
`TextII.noDescendingWithRange E : TextII.FoundationAxiom E → ∀ s : ℕ → U, (∀ n, E (s (n + 1)) (s n)) → (∃ X, ∀ z, E z X ↔ ∃ n, z = s n) → False`

`TextII.noDescendingWithRange E hFound s hStep hRange` で降下列を排除できます。列の値全体が対象になることを `hRange` として仮定しています。
-/
TheoremDoc TextII.noDescendingWithRange as "TextII.noDescendingWithRange"

/--
`TextII.chooseAll B : (∀ i, Nonempty (B i)) → Nonempty ((i : ι) → B i)`

`TextII.chooseAll B h` は各型 `B i` の非空性から、すべての添字で同時に値を選ぶ関数の非空性を示します。値の取り出しに `Classical.choice` を使っています。
-/
TheoremDoc TextII.chooseAll as "TextII.chooseAll"

/--
`TextII.explicitChoice : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1`

`TextII.explicitChoice` の存在を分解すると、選ぶ関数とその条件が得られます。全添字に共通の式で選べるので、`Classical.choice` は不要です。
-/
TheoremDoc TextII.explicitChoice as "TextII.explicitChoice"
