import Game.Topics.CantorTheorem

open Set

namespace TextII
set_option autoImplicit false

def restrictSet {α : Type*} (A : Set α) (P : α → Prop) : Set α :=
  {x | x ∈ A ∧ P x}
def smallInts : Set ℤ := {x | -3 ≤ x ∧ x ≤ 3}
def nonnegativeSmallInts : Set ℤ :=
  TextII.restrictSet TextII.smallInts (fun x => 0 ≤ x)
def allNonnegativeInts : Set ℤ := {x | 0 ≤ x}
def RussellSpec {U : Type*} (E : U → U → Prop) (R : U) : Prop :=
  ∀ x : U, E x R ↔ ¬ E x x
def Unrestricted {U : Type*} (E : U → U → Prop) : Prop :=
  ∀ P : U → Prop, ∃ R : U, ∀ x : U, E x R ↔ P x
def BoundedRussellSpec {U : Type*} (E : U → U → Prop) (A R : U) : Prop :=
  ∀ x : U, E x R ↔ E x A ∧ ¬ E x x
def ObjectSubset {U : Type*} (E : U → U → Prop) (B A : U) : Prop :=
  ∀ x : U, E x B → E x A
def toyMem (x y : Bool) : Prop := x = false ∧ y = true

theorem memRestrictSet {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  rfl

theorem restrictSetSubset {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  intro x hx
  change x ∈ A ∧ P x at hx
  exact hx.1

theorem russellSelf {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  exact hR R

theorem russellContradiction {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR
  exact TextII.cantorNotIffNot (E R R) h

theorem noRussellObject {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  intro h
  rcases h with ⟨R, hR⟩
  exact TextII.russellContradiction E R hR

theorem unrestrictedGivesRussell {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  exact h (fun x => ¬ E x x)

theorem unrestrictedImpossible {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  intro h
  have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h
  exact TextII.noRussellObject E hex

theorem unrestrictedGivesUniversal {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  rcases h (fun x => x = x) with ⟨V, hV⟩
  refine ⟨V, ?_⟩
  intro x
  exact (hV x).mpr rfl

theorem boundedRussellMem {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  exact hR x

theorem boundedRussellSubset {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  intro x hx
  have h : E x A ∧ ¬ E x x := (hR x).mp hx
  exact h.1

theorem boundedRussellNoSelf {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2 hRR

theorem boundedRussellIff {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  constructor
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2
  intro hnRR
  have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩
  exact (hR R).mpr h

theorem boundedRussellNotMem {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  intro hRA
  have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA
  exact TextII.cantorNotIffNot (E R R) hi

theorem boundedRussellBoth {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  constructor
  exact TextII.boundedRussellSubset E A R hR
  exact TextII.boundedRussellNotMem E A R hR

theorem toyNoSelf (x : Bool) : ¬ TextII.toyMem x x := by
  cases x <;> simp [TextII.toyMem]

theorem toyBounded : TextII.BoundedRussellSpec TextII.toyMem true true := by
  intro x
  change TextII.toyMem x true ↔ TextII.toyMem x true ∧ ¬ TextII.toyMem x x
  constructor
  intro hx
  exact ⟨hx, TextII.toyNoSelf x⟩
  intro hx
  exact hx.1

theorem noUniversalGivenBounded {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  intro h
  rcases h with ⟨V, hV⟩
  rcases hSep V with ⟨R, hR⟩
  have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR
  exact hn (hV R)

theorem russellDirect {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have hi : E R R ↔ ¬ E R R := hR R
  have hn : ¬ E R R := fun hp => (hi.mp hp) hp
  have hp : E R R := hi.mpr hn
  exact hn hp

end TextII

/-- 既存の集合 A に属し、条件 P を満たす元だけを集める部分集合です。 -/
DefinitionDoc TextII.restrictSet as "TextII.restrictSet"
/-- −3 以上 3 以下の整数全体です。 -/
DefinitionDoc TextII.smallInts as "TextII.smallInts"
/-- smallInts のうち非負の整数を取り出した集合です。 -/
DefinitionDoc TextII.nonnegativeSmallInts as "TextII.nonnegativeSmallInts"
/-- 非負整数全体です。対象は整数型に限定されています。 -/
DefinitionDoc TextII.allNonnegativeInts as "TextII.allNonnegativeInts"
/-- 抽象的な所属関係 E に関する Russell の条件です。対象 R の存在を主張する定義ではありません。 -/
DefinitionDoc TextII.RussellSpec as "TextII.RussellSpec"
/-- 任意の条件を満たす対象を集めた対象が存在する、という高階論理による教材用の内包原理です。 -/
DefinitionDoc TextII.Unrestricted as "TextII.Unrestricted"
/-- 出発点 A に限定した Russell の部分集合が満たす条件です。存在は別途仮定します。 -/
DefinitionDoc TextII.BoundedRussellSpec as "TextII.BoundedRussellSpec"
/-- E によって表した部分集合の関係です。通常の Set α の包含とは区別します。 -/
DefinitionDoc TextII.ObjectSubset as "TextII.ObjectSubset"
/-- false を空集合、true を空集合だけを含む集合に見立てた小さな所属関係です。ZFC のモデルではありません。 -/
DefinitionDoc TextII.toyMem as "TextII.toyMem"
/-- 限定された集合形成：所属条件。 -/
TheoremDoc TextII.memRestrictSet as "TextII.memRestrictSet"
/-- 限定して作った集合は元の集合の部分集合。 -/
TheoremDoc TextII.restrictSetSubset as "TextII.restrictSetSubset"
/-- Russellの条件に自分自身を代入する。 -/
TheoremDoc TextII.russellSelf as "TextII.russellSelf"
/-- Russellの逆理：仮定から矛盾。 -/
TheoremDoc TextII.russellContradiction as "TextII.russellContradiction"
/-- Russellの条件を満たす対象は存在しない。 -/
TheoremDoc TextII.noRussellObject as "TextII.noRussellObject"
/-- 無制限な内包からRussellの条件を得る。 -/
TheoremDoc TextII.unrestrictedGivesRussell as "TextII.unrestrictedGivesRussell"
/-- 演習22.1(1)：無制限な内包原理は成立しない。 -/
TheoremDoc TextII.unrestrictedImpossible as "TextII.unrestrictedImpossible"
/-- 無制限な内包を仮定すると普遍集合が得られる。 -/
TheoremDoc TextII.unrestrictedGivesUniversal as "TextII.unrestrictedGivesUniversal"
/-- 限定されたRussellの条件。 -/
TheoremDoc TextII.boundedRussellMem as "TextII.boundedRussellMem"
/-- 補充演習A：R(A)はAの部分集合。 -/
TheoremDoc TextII.boundedRussellSubset as "TextII.boundedRussellSubset"
/-- 限定されたRussellの対象も自己所属しない。 -/
TheoremDoc TextII.boundedRussellNoSelf as "TextII.boundedRussellNoSelf"
/-- 追加仮定の下で自己所属と否定が同値になる。 -/
TheoremDoc TextII.boundedRussellIff as "TextII.boundedRussellIff"
/-- 演習22.1(2)：R(A)はAの元ではない。 -/
TheoremDoc TextII.boundedRussellNotMem as "TextII.boundedRussellNotMem"
/-- 部分集合であることと元でないことは両立する。 -/
TheoremDoc TextII.boundedRussellBoth as "TextII.boundedRussellBoth"
/-- 具体例：二つの対象に自己所属はない。 -/
TheoremDoc TextII.toyNoSelf as "TextII.toyNoSelf"
/-- 具体例：R(A)=Aとなる場合。 -/
TheoremDoc TextII.toyBounded as "TextII.toyBounded"
/-- 補充演習B：限定された集合形成から普遍集合を否定する。 -/
TheoremDoc TextII.noUniversalGivenBounded as "TextII.noUniversalGivenBounded"
/-- 補充演習C：Russellの逆理を直接証明する。 -/
TheoremDoc TextII.russellDirect as "TextII.russellDirect"
