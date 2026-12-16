import Game.Topics.Relations

namespace TextII

def modRel (d m n : ℤ) : Prop := ∃ k : ℤ, m - n = d * k

def eqClass {α : Type*} (R : α → α → Prop) (a : α) : Set α := {x | R x a}

theorem mem_eqClass {α : Type*} {R : α → α → Prop} {x a : α} :
    x ∈ eqClass R a ↔ R x a := Iff.rfl

def classes {α : Type*} (R : α → α → Prop) : Set (Set α) := {S | ∃ a : α, S = eqClass R a}

def IsPartition {α : Type*} (P : Set (Set α)) : Prop :=
  (∀ S ∈ P, ∃ x, x ∈ S) ∧
  (∀ S ∈ P, ∀ T ∈ P, ∀ x, x ∈ S → x ∈ T → S = T) ∧
  (∀ x : α, ∃ S ∈ P, x ∈ S)

def sameBlock {α : Type*} (P : Set (Set α)) (a b : α) : Prop := ∃ S ∈ P, a ∈ S ∧ b ∈ S

def class4 (r : ℤ) : Set ℤ := eqClass (modRel 4) r

def oddBlock : Set ℕ := {1, 3}
def evenBlock : Set ℕ := {2, 4}
def blocks : Set (Set ℕ) := {oddBlock, evenBlock}

theorem mem_blocks {S : Set ℕ} : S ∈ blocks ↔ S = oddBlock ∨ S = evenBlock := Iff.rfl

/-- 任意の法についての反射性。 -/
theorem modRelRefl (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  intro m
  unfold TextII.modRel
  refine ⟨0, ?_⟩
  ring

/-- 任意の法についての対称性。 -/
theorem modRelSymm (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  intro m n hmn
  rcases hmn with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨-k, ?_⟩
  nlinarith only [hk]

/-- 任意の法についての推移性。 -/
theorem modRelTrans (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  intro m n p hmn hnp
  rcases hmn with ⟨k, hk⟩
  rcases hnp with ⟨l, hl⟩
  unfold TextII.modRel
  refine ⟨k + l, ?_⟩
  nlinarith only [hk, hl]

/-- 合同関係は同値関係。 -/
theorem modRelEquiv (d : ℤ) : Equivalence (TextII.modRel d) := by
  constructor
  exact TextII.modRelRefl d
  exact fun {m n} hmn => TextII.modRelSymm d m n hmn
  exact fun {m n p} hmn hnp => TextII.modRelTrans d m n p hmn hnp

def modSetoid (d : ℤ) : Setoid ℤ where
  r := modRel d
  iseqv := modRelEquiv d

abbrev ModThree := Quotient (modSetoid 3)

def q3 (a : ℤ) : ModThree := Quotient.mk (modSetoid 3) a

/-- 共通の元を持つ同値類は一致。 -/
theorem classEqOfCommon {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) (hc : ∃ x : α, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) : TextII.eqClass R a = TextII.eqClass R b := by
  rcases hc with ⟨x, hxa, hxb⟩
  simp only [TextII.mem_eqClass] at hxa
  simp only [TextII.mem_eqClass] at hxb
  have hax : R a x := h.symm hxa
  have hab : R a b := h.trans hax hxb
  apply Set.ext
  intro y
  simp only [TextII.mem_eqClass]
  constructor
  intro hya
  exact h.trans hya hab
  intro hyb
  exact h.trans hyb (h.symm hab)

/-- 同値性と同値類の等号。 -/
theorem classEqIff {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : R a b ↔ TextII.eqClass R a = TextII.eqClass R b := by
  constructor
  intro hab
  apply TextII.classEqOfCommon h a b
  refine ⟨a, ?_, ?_⟩
  exact h.refl a
  exact hab
  intro heq
  have ha : a ∈ TextII.eqClass R a := h.refl a
  rw [heq] at ha
  exact ha

/-- 分割の準備：各同値類は空でない。 -/
theorem classNonempty {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  rcases hS with ⟨a, heq⟩
  subst S
  exact ⟨a, h.refl a⟩

/-- 分割の準備：交わるブロックは一致する。 -/
theorem classOverlap {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S T : Set α) (hS : S ∈ TextII.classes R) (hT : T ∈ TextII.classes R) (x : α) (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  rcases hS with ⟨a, ha⟩
  subst S
  rcases hT with ⟨b, hb⟩
  subst T
  exact TextII.classEqOfCommon h a b ⟨x, hxS, hxT⟩

/-- 分割の準備：同値類で全体を覆う。 -/
theorem classCover {α : Type*} {R : α → α → Prop} (h : Equivalence R) (x : α) : ∃ S ∈ TextII.classes R, x ∈ S := by
  refine ⟨TextII.eqClass R x, ?_, ?_⟩
  exact ⟨x, rfl⟩
  exact h.refl x

/-- 同値関係から分割を作る。 -/
theorem classesPartition {α : Type*} {R : α → α → Prop} (h : Equivalence R) : TextII.IsPartition (TextII.classes R) := by
  unfold TextII.IsPartition
  constructor
  intro S hS
  exact TextII.classNonempty h S hS
  constructor
  intro S hS T hT x hxS hxT
  exact TextII.classOverlap h S T hS hT x hxS hxT
  intro x
  exact TextII.classCover h x

/-- 分割から作る関係：反射性。 -/
theorem sameBlockRefl {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  intro a
  rcases hP.2.2 a with ⟨S, hS, ha⟩
  exact ⟨S, hS, ha, ha⟩

/-- 分割から作る関係：対称性。 -/
theorem sameBlockSymm {α : Type*} (P : Set (Set α)) : TextII.RelSymm (TextII.sameBlock P) := by
  intro a b hab
  rcases hab with ⟨S, hS, ha, hb⟩
  exact ⟨S, hS, hb, ha⟩

/-- 分割から作る関係：推移性。 -/
theorem sameBlockTrans {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelTrans (TextII.sameBlock P) := by
  intro a b c hab hbc
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hbc with ⟨T, hT, hbT, hc⟩
  have hST : S = T := hP.2.1 S hS T hT b hb hbT
  rw [← hST] at hc
  exact ⟨S, hS, ha, hc⟩

/-- 分割から同値関係を作る。 -/
theorem partitionEquiv {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : Equivalence (TextII.sameBlock P) := by
  constructor
  exact TextII.sameBlockRefl hP
  exact fun {a b} hab => TextII.sameBlockSymm P a b hab
  exact fun {a b c} hab hbc => TextII.sameBlockTrans hP a b c hab hbc

/-- 同値関係を一往復して復元する。 -/
theorem relationRoundTrip {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : TextII.sameBlock (TextII.classes R) a b ↔ R a b := by
  constructor
  intro hab
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hS with ⟨c, heq⟩
  subst S
  simp only [TextII.mem_eqClass] at ha
  simp only [TextII.mem_eqClass] at hb
  exact h.trans ha (h.symm hb)
  intro hab
  exact ⟨TextII.eqClass R b, ⟨b, rfl⟩, hab, h.refl b⟩

/-- 分割の復元の準備：ブロックと同値類の一致。 -/
theorem blockClassEq {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  apply Set.ext
  intro x
  simp only [TextII.mem_eqClass]
  constructor
  intro hx
  rcases hx with ⟨T, hT, hxT, haT⟩
  have hTS : T = S := hP.2.1 T hT S hS a haT ha
  rw [← hTS]
  exact hxT
  intro hx
  exact ⟨S, hS, hx, ha⟩

/-- 分割を一往復して復元する。 -/
theorem partitionRoundTrip {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.classes (TextII.sameBlock P) = P := by
  apply Set.ext
  intro S
  constructor
  intro hS
  rcases hS with ⟨a, heq⟩
  subst S
  rcases hP.2.2 a with ⟨T, hT, ha⟩
  rw [TextII.blockClassEq hP T hT a ha]
  exact hT
  intro hS
  rcases hP.1 S hS with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [TextII.blockClassEq hP S hS a ha]

/-- 法4の同値類の具体的な形。 -/
theorem class4Description (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  apply Set.ext
  intro x
  simp only [TextII.class4, TextII.mem_eqClass, TextII.modRel, Set.mem_ofPred_eq]
  constructor
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega

/-- 整数は剰余と合同。 -/
theorem mod4Remainder (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  refine ⟨n / 4, ?_⟩
  omega

/-- 剰余は四通り。 -/
theorem mod4RemainderCases (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  omega

/-- 同値類は四つの候補に限られる。 -/
theorem mod4Four (n : ℤ) : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3 := by
  have hmod := TextII.mod4Remainder n
  have heq := (TextII.classEqIff (TextII.modRelEquiv 4) _ _).mp hmod
  have hr := TextII.mod4RemainderCases n
  rcases hr with h0 | h1 | h2 | h3
  left
  rw [h0] at heq
  exact heq
  right
  left
  rw [h1] at heq
  exact heq
  right
  right
  left
  rw [h2] at heq
  exact heq
  right
  right
  right
  rw [h3] at heq
  exact heq

/-- 四つの同値類は互いに異なる。 -/
theorem mod4Distinct (r s : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) (hs0 : 0 ≤ s) (hs4 : s < 4) (hne : r ≠ s) : TextII.class4 r ≠ TextII.class4 s := by
  intro heq
  have hr : TextII.modRel 4 r s := (TextII.classEqIff (TextII.modRelEquiv 4) r s).mpr heq
  rcases hr with ⟨k, hk⟩
  omega

/-- 商集合を列挙する。 -/
theorem mod4Classes : TextII.classes (TextII.modRel 4) = ({TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3} : Set (Set ℤ)) := by
  apply Set.ext
  intro S
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  intro hS
  rcases hS with ⟨n, heq⟩
  subst S
  exact TextII.mod4Four n
  intro hS
  rcases hS with h0 | h1 | h2 | h3
  subst S
  exact ⟨0, rfl⟩
  subst S
  exact ⟨1, rfl⟩
  subst S
  exact ⟨2, rfl⟩
  subst S
  exact ⟨3, rfl⟩

/-- 二つのブロックへの所属条件。 -/
theorem blockRelIff (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  constructor
  intro h
  rcases h with ⟨S, hS, ha, hb⟩
  rw [TextII.mem_blocks] at hS
  rcases hS with hS | hS
  subst S
  left
  exact ⟨ha, hb⟩
  subst S
  right
  exact ⟨ha, hb⟩
  intro h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  refine ⟨TextII.oddBlock, ?_, ha, hb⟩
  rw [TextII.mem_blocks]
  left
  rfl
  refine ⟨TextII.evenBlock, ?_, ha, hb⟩
  rw [TextII.mem_blocks]
  right
  rfl

/-- 分割が定める関係を列挙する。 -/
theorem blockPairs : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  apply Set.ext
  intro p
  rcases p with ⟨a, b⟩
  rw [Set.mem_ofPred_eq]
  rw [TextII.blockRelIff]
  simp only [TextII.oddBlock, TextII.evenBlock]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [TextII.pairEqIff]
  omega

end TextII

/-- 反射性・対称性・推移性をまとめた述語。h.refl、h.symm、h.trans で各性質を利用する。 -/
DefinitionDoc Equivalence as "Equivalence"
/-- m-n=d*k となる整数 k が存在する合同関係。 -/
DefinitionDoc TextII.modRel as "TextII.modRel"
/-- R x a を満たす x 全体の集合。 -/
DefinitionDoc TextII.eqClass as "TextII.eqClass"
/-- ある代表元の同値類として表せる集合全体。 -/
DefinitionDoc TextII.classes as "TextII.classes"
/-- 非空性、共通の元があれば一致、全体を覆うという三条件。台集合は型全体。 -/
DefinitionDoc TextII.IsPartition as "TextII.IsPartition"
/-- 共通のブロックに属するという関係。 -/
DefinitionDoc TextII.sameBlock as "TextII.sameBlock"
/-- 型上の関係と同値性の証明をまとめる構造。 -/
DefinitionDoc Setoid as "Setoid"
/-- Setoid から作る商型。Quotient.mk は代表元を商の元へ移す。 -/
DefinitionDoc Quotient as "Quotient"
/-- 整数上の合同関係をまとめた Setoid。 -/
DefinitionDoc TextII.modSetoid as "TextII.modSetoid"
/-- 法3の合同関係で割った商型。 -/
DefinitionDoc TextII.ModThree as "TextII.ModThree"
/-- 代表元から法3の商型の元を作る関数。 -/
DefinitionDoc TextII.q3 as "TextII.q3"
/-- 法4の合同関係の同値類。 -/
DefinitionDoc TextII.class4 as "TextII.class4"
/-- 自然数1と3からなるブロック。 -/
DefinitionDoc TextII.oddBlock as "TextII.oddBlock"
/-- 自然数2と4からなるブロック。 -/
DefinitionDoc TextII.evenBlock as "TextII.evenBlock"
/-- 奇数ブロックと偶数ブロック。自然数全体の分割ではない。 -/
DefinitionDoc TextII.blocks as "TextII.blocks"
/-- 代表元の同値性から商型の等号を導く。 -/
TheoremDoc Quotient.sound as "Quotient.sound"
/-- 商型の等号から代表元の同値性を導く。 -/
TheoremDoc Quotient.exact as "Quotient.exact"
/-- 任意の法についての反射性。 -/
TheoremDoc TextII.modRelRefl as "TextII.modRelRefl"
/-- 任意の法についての対称性。 -/
TheoremDoc TextII.modRelSymm as "TextII.modRelSymm"
/-- 任意の法についての推移性。 -/
TheoremDoc TextII.modRelTrans as "TextII.modRelTrans"
/-- 合同関係は同値関係。 -/
TheoremDoc TextII.modRelEquiv as "TextII.modRelEquiv"
/-- 共通の元を持つ同値類は一致。 -/
TheoremDoc TextII.classEqOfCommon as "TextII.classEqOfCommon"
/-- 同値性と同値類の等号。 -/
TheoremDoc TextII.classEqIff as "TextII.classEqIff"
/-- 分割の準備：各同値類は空でない。 -/
TheoremDoc TextII.classNonempty as "TextII.classNonempty"
/-- 分割の準備：交わるブロックは一致する。 -/
TheoremDoc TextII.classOverlap as "TextII.classOverlap"
/-- 分割の準備：同値類で全体を覆う。 -/
TheoremDoc TextII.classCover as "TextII.classCover"
/-- 同値関係から分割を作る。 -/
TheoremDoc TextII.classesPartition as "TextII.classesPartition"
/-- 分割から作る関係：反射性。 -/
TheoremDoc TextII.sameBlockRefl as "TextII.sameBlockRefl"
/-- 分割から作る関係：対称性。 -/
TheoremDoc TextII.sameBlockSymm as "TextII.sameBlockSymm"
/-- 分割から作る関係：推移性。 -/
TheoremDoc TextII.sameBlockTrans as "TextII.sameBlockTrans"
/-- 分割から同値関係を作る。 -/
TheoremDoc TextII.partitionEquiv as "TextII.partitionEquiv"
/-- 同値関係を一往復して復元する。 -/
TheoremDoc TextII.relationRoundTrip as "TextII.relationRoundTrip"
/-- 分割の復元の準備：ブロックと同値類の一致。 -/
TheoremDoc TextII.blockClassEq as "TextII.blockClassEq"
/-- 分割を一往復して復元する。 -/
TheoremDoc TextII.partitionRoundTrip as "TextII.partitionRoundTrip"
/-- 法4の同値類の具体的な形。 -/
TheoremDoc TextII.class4Description as "TextII.class4Description"
/-- 整数は剰余と合同。 -/
TheoremDoc TextII.mod4Remainder as "TextII.mod4Remainder"
/-- 剰余は四通り。 -/
TheoremDoc TextII.mod4RemainderCases as "TextII.mod4RemainderCases"
/-- 同値類は四つの候補に限られる。 -/
TheoremDoc TextII.mod4Four as "TextII.mod4Four"
/-- 四つの同値類は互いに異なる。 -/
TheoremDoc TextII.mod4Distinct as "TextII.mod4Distinct"
/-- 商集合を列挙する。 -/
TheoremDoc TextII.mod4Classes as "TextII.mod4Classes"
/-- 二つのブロックへの所属条件。 -/
TheoremDoc TextII.blockRelIff as "TextII.blockRelIff"
/-- 分割が定める関係を列挙する。 -/
TheoremDoc TextII.blockPairs as "TextII.blockPairs"

/-- `rw [TextII.mem_eqClass]` で同値類への所属を二項関係に直せます。複数の箇所なら `simp only [TextII.mem_eqClass]` が便利です。 -/
TheoremDoc TextII.mem_eqClass as "TextII.mem_eqClass"

/-- ブロック族への所属を二つの集合のどちらかに等しいという選言に直します。 -/
TheoremDoc TextII.mem_blocks as "TextII.mem_blocks"
