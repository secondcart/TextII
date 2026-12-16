import Game.Topics.SetFamilies
import Mathlib.Data.Set.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

namespace TextII

/-- 自然数 1 と 2 を元とする有限集合。 -/
def two : Finset ℕ := {1, 2}

/-- Kuratowski の構成。Lean の Prod 型とは異なる。 -/
def kuratowski {α : Type*} (a b : α) : Set (Set α) := {{a}, {a, b}}

/-- 三つの相異なる文字。 -/
inductive Letter where
  | a
  | b
  | c
  deriving DecidableEq

/-- 三つの文字を元とする有限集合。 -/
def letters : Finset Letter := {Letter.a, Letter.b, Letter.c}

/-- この問題の集合 A。 -/
def exerciseA : Finset ℕ := {1, 2, 3}

/-- この問題の集合 B。 -/
def exerciseB : Finset ℕ := {4, 5}

/-- 冪集合の要素数。 -/
theorem powersetCard {α : Type*} (A : Finset α) : A.powerset.card = 2 ^ A.card := by
  exact Finset.card_powerset A

/-- 順序対の等号と成分の等号。 -/
theorem pairEqIff {α β : Type*} (a c : α) (b d : β) : ((a, b) : α × β) = (c, d) ↔ a = c ∧ b = d := by
  constructor
  intro h
  constructor
  exact congrArg (fun p : α × β => p.1) h
  exact congrArg (fun p : α × β => p.2) h
  intro h
  rcases h with ⟨hac, hbd⟩
  subst c
  subst d
  rfl

end TextII

/-- 集合のすべての部分集合からなる集合。 -/
DefinitionDoc Set.powerset as "Set.powerset"
/-- 有限集合を表す型。 -/
DefinitionDoc Finset as "Finset"
/-- 有限集合の要素数。 -/
DefinitionDoc Finset.card as "Finset.card"
/-- 自然数 1 と 2 の有限集合。 -/
DefinitionDoc TextII.two as "TextII.two"
/-- 有限集合の全部分集合からなる有限集合。 -/
DefinitionDoc Finset.powerset as "Finset.powerset"
/-- Kuratowski の順序対を表す集合による構成。 -/
DefinitionDoc TextII.kuratowski as "TextII.kuratowski"
/-- 二つの集合の直積。 -/
DefinitionDoc Set.prod as "Set.prod"
/-- 有限集合の直積。 -/
DefinitionDoc Finset.product as "Finset.product"
/-- 三つの異なる元 a,b,c を持つ型。 -/
DefinitionDoc TextII.Letter as "TextII.Letter"
/-- Letter の三つの元からなる有限集合。 -/
DefinitionDoc TextII.letters as "TextII.letters"
/-- この問題の有限集合 A。 -/
DefinitionDoc TextII.exerciseA as "TextII.exerciseA"
/-- この問題の有限集合 B。 -/
DefinitionDoc TextII.exerciseB as "TextII.exerciseB"
/-- 冪集合の要素数は 2 の元の集合の要素数乗。 -/
TheoremDoc Finset.card_powerset as "Finset.card_powerset"
/-- 等号の両辺に同じ関数を適用して得られる等号。 -/
TheoremDoc congrArg as "congrArg"
/-- 順序対の等号と成分ごとの等号の連言は同値。 -/
TheoremDoc TextII.pairEqIff as "TextII.pairEqIff"
/-- 直積の要素数は両有限集合の要素数の積。 -/
TheoremDoc Finset.card_product as "Finset.card_product"
/-- 三元の列挙集合の要素数が3であることは、三元が相異なることと同値。 -/
TheoremDoc Finset.card_triple_eq_three_iff as "Finset.card_triple_eq_three_iff"
/-- 有限集合の冪集合の要素数。 -/
TheoremDoc TextII.powersetCard as "TextII.powersetCard"

/-- 部分型の元の値が等しければ元が等しい。 -/
TheoremDoc Subtype.ext as "Subtype.ext"

/-- 順序対の各成分が等しければ順序対が等しい。 -/
TheoremDoc Prod.ext as "Prod.ext"
