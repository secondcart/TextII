import Game.Doc.Sets

namespace TextII

/-- 平方が4未満の実数全体。 -/
def squareBelowFour : Set ℝ := {x : ℝ | x ^ 2 < 4}

/-- 数・一点集合・空集合の簡易的な符号。一般の集合論の実装ではない。 -/
inductive Obj where
  | num (n : ℤ)
  | single (x : Obj)
  | empty
  deriving DecidableEq

/-- 数1と一点集合の符号からなる集合。 -/
def mixedC : Set Obj := {Obj.num 1, Obj.single (Obj.num 1)}

/-- 数1と数2の符号からなる集合。 -/
def mixedA : Set Obj := {Obj.num 1, Obj.num 2}

/-- 命題6.2：等号と双方向の包含。 -/
theorem eqIffSubsetBoth {α : Type*} (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  constructor
  intro h
  subst B
  constructor
  intro x hx
  exact hx
  intro x hx
  exact hx
  intro h
  rcases h with ⟨hAB, hBA⟩
  ext x
  constructor
  intro hx
  exact hAB hx
  intro hx
  exact hBA hx

/-- 空集合は任意の集合の部分集合。 -/
theorem emptySubset {α : Type*} (A : Set α) : (∅ : Set α) ⊆ A := by
  intro x hx
  change False at hx
  exact False.elim hx

end TextII

/-- 平方が4未満の実数全体。 -/
DefinitionDoc TextII.squareBelowFour as "squareBelowFour"
/-- 数、一点集合、空集合の符号を表す型。 -/
DefinitionDoc TextII.Obj as "Obj"
/-- 数1と一点集合の符号の集合。 -/
DefinitionDoc TextII.mixedC as "mixedC"
/-- 数1と数2の符号の集合。 -/
DefinitionDoc TextII.mixedA as "mixedA"
/-- 集合の等号と双方向の包含の同値。 -/
TheoremDoc TextII.eqIffSubsetBoth as "eqIffSubsetBoth"
/-- 空集合は任意の集合の部分集合。 -/
TheoremDoc TextII.emptySubset as "emptySubset"
