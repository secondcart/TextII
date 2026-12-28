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
  intro m n hmn
  exact TextII.modRelSymm d m n hmn
  intro m n p hmn hnp
  exact TextII.modRelTrans d m n p hmn hnp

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
  ext y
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
  intro a b hab
  exact TextII.sameBlockSymm P a b hab
  intro a b c hab hbc
  exact TextII.sameBlockTrans hP a b c hab hbc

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
  ext x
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
  ext S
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
  ext x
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
  ext S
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

/-- ブロック族が定める関係を列挙する。 -/
theorem blockPairs : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  ext p
  rcases p with ⟨a, b⟩
  rw [Set.mem_ofPred_eq]
  rw [TextII.blockRelIff]
  simp only [TextII.oddBlock, TextII.evenBlock]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [TextII.pairEqIff]
  omega

end TextII

/-- `h : Equivalence R` は反射性・対称性・推移性をまとめた証明です。`h.refl a : R a a`、`h.symm : R a b → R b a`、`h.trans : R a b → R b c → R a c` と使えます。例えば `h.trans hab hbc` では a, b, c を二つの証明から Lean が推論します。逆に `constructor` で三条件を証明するときは、対称性の `∀ {x y}, …` も `intro a b hab` で受け取れます。 -/
DefinitionDoc Equivalence as "Equivalence"

/-- `TextII.modRel d m n ↔ ∃ k : ℤ, m - n = d * k` です。`rcases h with ⟨k, hk⟩` で倍率と差の等式を取り出します。d は整数で、法が 0 の場合には等号と同じ関係になります。 -/
DefinitionDoc TextII.modRel as "TextII.modRel"

/-- `TextII.eqClass R a = {x | R x a}` です。a を代表元として、a と関係する元を集めます。`x ∈ TextII.eqClass R a` は `R x a` と読めます。引数の順に注意しましょう。 -/
DefinitionDoc TextII.eqClass as "TextII.eqClass"

/-- `TextII.classes R = {S | ∃ a, S = TextII.eqClass R a}` です。ここでの元 S は集合です。`rcases hS with ⟨a, heq⟩` で代表元 a と等式 heq を取り出せます。 -/
DefinitionDoc TextII.classes as "TextII.classes"

/-- `TextII.IsPartition P = ((∀ S ∈ P, ∃ x, x ∈ S) ∧ (∀ S ∈ P, ∀ T ∈ P, ∀ x, x ∈ S → x ∈ T → S = T) ∧ (∀ x, ∃ S ∈ P, x ∈ S))`

`hP : TextII.IsPartition P` には三つの条件が入っています。

- `hP.1` は各ブロックが空でないことを保証します。
- `hP.2.1` は元を一つでも共有するブロックどうしが一致することを表します。
- `hP.2.2 a` から、元 a を含むブロックを取り出せます。 -/
DefinitionDoc TextII.IsPartition as "TextII.IsPartition"

/-- `TextII.sameBlock P a b = (∃ S ∈ P, a ∈ S ∧ b ∈ S)`

`rcases hab with ⟨S, hS, ha, hb⟩` で二つの元に共通するブロックと三つの所属条件を取り出します。P が分割でなくてもこの関係は定義できます。 -/
DefinitionDoc TextII.sameBlock as "TextII.sameBlock"

/-- `s : Setoid α` には、関係 `s.r : α → α → Prop` と証明 `s.iseqv : Equivalence s.r` が入ります。s が使われているとき、画面の `a ≈ b` は `s.r a b` と読みます。 -/
DefinitionDoc Setoid as "Setoid"

/-- `Quotient s : Type*`

`Quotient s` は `s : Setoid α` で定めた商型です。`Quotient.mk s a : Quotient s` は代表元 a から作る商の元で、画面では `⟦a⟧` と表示されます。`apply Quotient.sound` で商の等号を代表元の関係に帰着できます。 -/
DefinitionDoc Quotient as "Quotient"

/-- `(TextII.modSetoid d).r a b = TextII.modRel d a b`

整数上の合同関係とその同値性の証明 `TextII.modRelEquiv d` をまとめます。`Quotient (TextII.modSetoid d)` が対応する商型です。 -/
DefinitionDoc TextII.modSetoid as "TextII.modSetoid"

/-- `TextII.ModThree = Quotient (TextII.modSetoid 3)` です。法 3 で合同な整数を同じ元として扱う型です。`TextII.q3 a : TextII.ModThree` で整数をこの型の元に移します。 -/
DefinitionDoc TextII.ModThree as "TextII.ModThree"

/-- `TextII.q3 a = Quotient.mk (TextII.modSetoid 3) a` です。`unfold TextII.q3` で `⟦a⟧` という表示になります。ここで商の等号に `Quotient.sound` を使うと、`a ≈ b` は `TextII.modRel 3 a b` を意味します。 -/
DefinitionDoc TextII.q3 as "TextII.q3"

/-- `TextII.class4 r = TextII.eqClass (TextII.modRel 4) r` です。`simp only [TextII.class4, TextII.mem_eqClass]` で同値類への所属を法 4 の合同に直せます。 -/
DefinitionDoc TextII.class4 as "TextII.class4"

/-- `TextII.oddBlock = ({1, 3} : Set ℕ)` です。`unfold TextII.oddBlock` で二つの候補を確認できます。自然数の奇数をすべて集めた集合とは異なります。 -/
DefinitionDoc TextII.oddBlock as "TextII.oddBlock"

/-- `TextII.evenBlock = ({2, 4} : Set ℕ)` です。`unfold TextII.evenBlock` で二つの候補を確認できます。自然数の偶数をすべて集めた集合とは異なります。 -/
DefinitionDoc TextII.evenBlock as "TextII.evenBlock"

/-- `TextII.blocks = {TextII.oddBlock, TextII.evenBlock}` です。`{1, 2, 3, 4}` を二つに分けますが、ℕ 全体を覆わないので `TextII.IsPartition TextII.blocks` は成り立ちません。`TextII.sameBlock TextII.blocks a b` で共通のブロックがあるか調べます。 -/
DefinitionDoc TextII.blocks as "TextII.blocks"

/-- `Quotient.sound : a ≈ b → ⟦a⟧ = ⟦b⟧` です。`apply Quotient.sound` で商の元の等号を代表元の同値性に戻します。法 3 では `1 ≈ 4` は `TextII.modRel 3 1 4` です。 -/
TheoremDoc Quotient.sound as "Quotient.sound"

/-- `Quotient.exact : ⟦a⟧ = ⟦b⟧ → a ≈ b` です。商の元が等しいという仮定 h に対し、`Quotient.exact h` で代表元が関係を満たすことを取り出します。 -/
TheoremDoc Quotient.exact as "Quotient.exact"

/-- `TextII.modRelRefl d : TextII.RelRefl (TextII.modRel d)` です。`TextII.modRelRefl d m` で m とそれ自身が法 d で合同だと示せます。 -/
TheoremDoc TextII.modRelRefl as "TextII.modRelRefl"

/-- `TextII.modRelSymm d : TextII.RelSymm (TextII.modRel d)` です。`TextII.modRelSymm d m n hmn` で合同の向きを逆にします。 -/
TheoremDoc TextII.modRelSymm as "TextII.modRelSymm"

/-- `TextII.modRelTrans d : TextII.RelTrans (TextII.modRel d)` です。`TextII.modRelTrans d m n p hmn hnp` で中間の n を通して m と p の合同を得ます。 -/
TheoremDoc TextII.modRelTrans as "TextII.modRelTrans"

/-- `TextII.modRelEquiv d : Equivalence (TextII.modRel d)` です。例えば `(TextII.modRelEquiv d).symm hmn` で合同の向きを逆にできます。`TextII.classEqIff` にも同値性の証明として渡せます。 -/
TheoremDoc TextII.modRelEquiv as "TextII.modRelEquiv"

/-- `TextII.classEqOfCommon h a b : (∃ x, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) → TextII.eqClass R a = TextII.eqClass R b` です。`h : Equivalence R` のもとで、共通の元 x が見つかれば `TextII.classEqOfCommon h a b ⟨x, hxa, hxb⟩` と使います。 -/
TheoremDoc TextII.classEqOfCommon as "TextII.classEqOfCommon"

/-- `TextII.classEqIff h a b : R a b ↔ TextII.eqClass R a = TextII.eqClass R b` です。`h : Equivalence R` のもとで、`(TextII.classEqIff h a b).mp hab` は関係から類の等号へ、`(TextII.classEqIff h a b).mpr heq` はその逆へ進みます。 -/
TheoremDoc TextII.classEqIff as "TextII.classEqIff"

/-- `TextII.classNonempty h S hS : ∃ x, x ∈ S` です。`h : Equivalence R` と `hS : S ∈ TextII.classes R` から、代表元を使って S が空でないと示します。 -/
TheoremDoc TextII.classNonempty as "TextII.classNonempty"

/-- `TextII.classOverlap h S T hS hT x hxS hxT : S = T` です。`h : Equivalence R` のもとで、二つの同値類と共通の元 x を指定します。`hxS : x ∈ S` と `hxT : x ∈ T` が最後の二つの引数です。 -/
TheoremDoc TextII.classOverlap as "TextII.classOverlap"

/-- `TextII.classCover h x : ∃ S ∈ TextII.classes R, x ∈ S` です。`h : Equivalence R` があれば、`rcases TextII.classCover h x with ⟨S, hS, hx⟩` で x を含む同値類が得られます。 -/
TheoremDoc TextII.classCover as "TextII.classCover"

/-- `TextII.classesPartition h : TextII.IsPartition (TextII.classes R)` です。`h : Equivalence R` から同値類全体が分割だと分かります。例えば `(TextII.classesPartition h).2.2 x` で x を覆う類の存在が従います。 -/
TheoremDoc TextII.classesPartition as "TextII.classesPartition"

/-- `TextII.sameBlockRefl hP : TextII.RelRefl (TextII.sameBlock P)` です。`hP : TextII.IsPartition P` のとき、`TextII.sameBlockRefl hP a` で a とそれ自身を含むブロックの存在を示せます。 -/
TheoremDoc TextII.sameBlockRefl as "TextII.sameBlockRefl"

/-- `TextII.sameBlockSymm P : TextII.RelSymm (TextII.sameBlock P)` です。`TextII.sameBlockSymm P a b hab` で二つの元を入れ替えます。P が分割であるという仮定は不要です。 -/
TheoremDoc TextII.sameBlockSymm as "TextII.sameBlockSymm"

/-- `TextII.sameBlockTrans hP : TextII.RelTrans (TextII.sameBlock P)` です。`hP : TextII.IsPartition P` があれば、`TextII.sameBlockTrans hP a b c hab hbc` で両端の元が同じブロックに属すると分かります。 -/
TheoremDoc TextII.sameBlockTrans as "TextII.sameBlockTrans"

/-- `TextII.partitionEquiv hP : Equivalence (TextII.sameBlock P)` です。`hP : TextII.IsPartition P` から同値関係を作ります。`(TextII.partitionEquiv hP).trans hab hbc` で推移性を使えます。 -/
TheoremDoc TextII.partitionEquiv as "TextII.partitionEquiv"

/-- `TextII.relationRoundTrip h a b : TextII.sameBlock (TextII.classes R) a b ↔ R a b` です。`h : Equivalence R` があれば、`rw [TextII.relationRoundTrip h]` で同じ類に入るという条件を元の関係に戻せます。 -/
TheoremDoc TextII.relationRoundTrip as "TextII.relationRoundTrip"

/-- `TextII.blockClassEq hP S hS a ha : TextII.eqClass (TextII.sameBlock P) a = S` です。分割のブロック `hS : S ∈ P` と `ha : a ∈ S` を使って、a の同値類を S に書き換えます。 -/
TheoremDoc TextII.blockClassEq as "TextII.blockClassEq"

/-- `TextII.partitionRoundTrip hP : TextII.classes (TextII.sameBlock P) = P` です。`hP : TextII.IsPartition P` なら `rw [TextII.partitionRoundTrip hP]` で作り直したブロック族を元の分割に戻せます。 -/
TheoremDoc TextII.partitionRoundTrip as "TextII.partitionRoundTrip"

/-- `TextII.class4Description r : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r}` です。`rw [TextII.class4Description]` で合同類を整数の式で記述した集合に直せます。 -/
TheoremDoc TextII.class4Description as "TextII.class4Description"

/-- `TextII.mod4Remainder n : TextII.modRel 4 n (n % 4)` です。`(TextII.classEqIff (TextII.modRelEquiv 4) _ _).mp (TextII.mod4Remainder n)` で代表元を余りに替えられます。 -/
TheoremDoc TextII.mod4Remainder as "TextII.mod4Remainder"

/-- `TextII.mod4RemainderCases n : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3` です。`rcases TextII.mod4RemainderCases n with h0 | h1 | h2 | h3` で余りに応じて場合分けします。 -/
TheoremDoc TextII.mod4RemainderCases as "TextII.mod4RemainderCases"

/-- `TextII.mod4Four n : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3` です。`exact TextII.mod4Four n` で n の同値類を四つの候補に絞れます。 -/
TheoremDoc TextII.mod4Four as "TextII.mod4Four"

/-- `TextII.mod4Distinct r s hr0 hr4 hs0 hs4 hne : TextII.class4 r ≠ TextII.class4 s` です。`0 ≤ r`、`r < 4`、`0 ≤ s`、`s < 4`、`r ≠ s` の証明を順に渡して、類が異なることを示します。 -/
TheoremDoc TextII.mod4Distinct as "TextII.mod4Distinct"

/-- `TextII.mod4Classes : TextII.classes (TextII.modRel 4) = {TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3}` です。`rw [TextII.mod4Classes]` で法 4 の同値類の集合を列挙に直します。 -/
TheoremDoc TextII.mod4Classes as "TextII.mod4Classes"

/-- `TextII.blockRelIff a b : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock)` です。`rw [TextII.blockRelIff]` で共通のブロックがどちらかを調べられます。 -/
TheoremDoc TextII.blockRelIff as "TextII.blockRelIff"

/-- `TextII.blockPairs : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = {(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)}` です。`rw [TextII.blockPairs]` でこの関係を順序対の集合として列挙できます。 -/
TheoremDoc TextII.blockPairs as "TextII.blockPairs"

/-- `TextII.mem_eqClass : x ∈ TextII.eqClass R a ↔ R x a` です。`rw [TextII.mem_eqClass]` で所属を関係に戻します。複数の箇所には `simp only [TextII.mem_eqClass]` が使えます。 -/
TheoremDoc TextII.mem_eqClass as "TextII.mem_eqClass"

/-- `TextII.mem_blocks : S ∈ TextII.blocks ↔ S = TextII.oddBlock ∨ S = TextII.evenBlock` です。`rw [TextII.mem_blocks] at hS` で所属の仮定を二つの等号の選言に直します。 -/
TheoremDoc TextII.mem_blocks as "TextII.mem_blocks"
