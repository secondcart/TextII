import Game.Topics.PowersetsProducts

namespace TextII

/-- 自然数全体の厳密な大小関係を順序対の集合として表す。 -/
def lessPairs : Set (ℕ × ℕ) := {p | p.1 < p.2}

def smallSet : Set ℕ := {1, 2, 3}
def smallLess : Set (ℕ × ℕ) := {p | p.1 ∈ smallSet ∧ p.2 ∈ smallSet ∧ p.1 < p.2}

def lessRel (a b : ℤ) : Prop := a < b

def relationOfSet {α β : Type*} (S : Set (α × β)) (a : α) (b : β) : Prop := (a, b) ∈ S

def setOfRelation {α β : Type*} (R : α → β → Prop) : Set (α × β) := {p | R p.1 p.2}

def RelRefl {α : Type*} (R : α → α → Prop) : Prop := ∀ a : α, R a a

def RelReflOn {α : Type*} (A : Set α) (R : α → α → Prop) : Prop := ∀ a ∈ A, R a a

def RelSymm {α : Type*} (R : α → α → Prop) : Prop := ∀ a b : α, R a b → R b a

def RelAntisymm {α : Type*} (R : α → α → Prop) : Prop := ∀ a b : α, R a b → R b a → a = b

def RelTrans {α : Type*} (R : α → α → Prop) : Prop := ∀ a b c : α, R a b → R b c → R a c

def leRel (a b : ℕ) : Prop := a ≤ b

def dvdRel (a b : ℤ) : Prop := ∃ k : ℤ, b = a * k

def evenDiff (a b : ℤ) : Prop := ∃ k : ℤ, a - b = 2 * k

/-- 整数の整除関係：反射性。 -/
theorem dvdRelRefl : TextII.RelRefl TextII.dvdRel := by
  unfold TextII.RelRefl
  intro a
  unfold TextII.dvdRel
  refine ⟨1, ?_⟩
  ring

/-- 整数の整除関係：推移性。 -/
theorem dvdRelTrans : TextII.RelTrans TextII.dvdRel := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  unfold TextII.dvdRel
  refine ⟨k * l, ?_⟩
  rw [hl, hk]
  ring

/-- 整数の整除関係：対称性の反例。 -/
theorem dvdRelNotSymm : ¬ TextII.RelSymm TextII.dvdRel := by
  intro h
  unfold TextII.RelSymm at h
  have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩
  have h21 : TextII.dvdRel 2 1 := h 1 2 h12
  rcases h21 with ⟨k, hk⟩
  omega

/-- 整数の整除関係：反対称性の反例。 -/
theorem dvdRelNotAntisymm : ¬ TextII.RelAntisymm TextII.dvdRel := by
  intro h
  unfold TextII.RelAntisymm at h
  have h1 : TextII.dvdRel 1 (-1) := ⟨-1, rfl⟩
  have h2 : TextII.dvdRel (-1) 1 := ⟨-1, rfl⟩
  have hbad : (1 : ℤ) = -1 := h 1 (-1) h1 h2
  norm_num at hbad

/-- 演習10.2(1)：反射性。 -/
theorem evenDiffRefl : TextII.RelRefl TextII.evenDiff := by
  unfold TextII.RelRefl
  intro a
  unfold TextII.evenDiff
  refine ⟨0, ?_⟩
  ring

/-- 演習10.2(2)：対称性。 -/
theorem evenDiffSymm : TextII.RelSymm TextII.evenDiff := by
  unfold TextII.RelSymm
  intro a b hab
  rcases hab with ⟨k, hk⟩
  unfold TextII.evenDiff
  refine ⟨-k, ?_⟩
  omega

/-- 演習10.2(3)：反対称性の反例。 -/
theorem evenDiffNotAntisymm : ¬ TextII.RelAntisymm TextII.evenDiff := by
  intro h
  unfold TextII.RelAntisymm at h
  have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩
  have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩
  have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20
  norm_num at hbad

/-- 演習10.2(4)：推移性。 -/
theorem evenDiffTrans : TextII.RelTrans TextII.evenDiff := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  unfold TextII.evenDiff
  refine ⟨k + l, ?_⟩
  omega

end TextII

/-- 自然数の厳密な大小関係を表す順序対の集合。 -/
DefinitionDoc TextII.lessPairs as "TextII.lessPairs"
/-- 1,2,3 からなる集合。 -/
DefinitionDoc TextII.smallSet as "TextII.smallSet"
/-- smallSet 上の厳密な大小関係。 -/
DefinitionDoc TextII.smallLess as "TextII.smallLess"
/-- 整数上の厳密な大小関係。 -/
DefinitionDoc TextII.lessRel as "TextII.lessRel"
/-- 順序対の集合を二引数の命題関数へ変換する。 -/
DefinitionDoc TextII.relationOfSet as "TextII.relationOfSet"
/-- 二引数の命題関数を順序対の集合へ変換する。 -/
DefinitionDoc TextII.setOfRelation as "TextII.setOfRelation"
/-- 任意の a について R a a が成立する性質。 -/
DefinitionDoc TextII.RelRefl as "TextII.RelRefl"
/-- 集合 A の元についてだけ反射性を要求する。 -/
DefinitionDoc TextII.RelReflOn as "TextII.RelReflOn"
/-- 任意の a,b について R a b から R b a が従う性質。 -/
DefinitionDoc TextII.RelSymm as "TextII.RelSymm"
/-- 双方向の関係が成り立つなら a=b となる性質。 -/
DefinitionDoc TextII.RelAntisymm as "TextII.RelAntisymm"
/-- R a b と R b c から R a c が従う性質。 -/
DefinitionDoc TextII.RelTrans as "TextII.RelTrans"
/-- 自然数上の順序関係 a ≤ b。 -/
DefinitionDoc TextII.leRel as "TextII.leRel"
/-- b=a*k となる整数 k が存在する関係。 -/
DefinitionDoc TextII.dvdRel as "TextII.dvdRel"
/-- a-b=2*k となる整数 k が存在する関係。 -/
DefinitionDoc TextII.evenDiff as "TextII.evenDiff"
/-- a ≤ a を示す。 -/
TheoremDoc le_refl as "le_refl"
/-- 自然数 n について n ≤ n+1。 -/
TheoremDoc Nat.le_succ as "Nat.le_succ"
/-- a ≤ b と b ≤ a から a=b を導く。 -/
TheoremDoc le_antisymm as "le_antisymm"
/-- a ≤ b と b ≤ c から a ≤ c を導く。 -/
TheoremDoc le_trans as "le_trans"
/-- 整数の整除関係：反射性。 -/
TheoremDoc TextII.dvdRelRefl as "TextII.dvdRelRefl"
/-- 整数の整除関係：推移性。 -/
TheoremDoc TextII.dvdRelTrans as "TextII.dvdRelTrans"
/-- 整数の整除関係：対称性の反例。 -/
TheoremDoc TextII.dvdRelNotSymm as "TextII.dvdRelNotSymm"
/-- 整数の整除関係：反対称性の反例。 -/
TheoremDoc TextII.dvdRelNotAntisymm as "TextII.dvdRelNotAntisymm"
/-- 演習10.2(1)：反射性。 -/
TheoremDoc TextII.evenDiffRefl as "TextII.evenDiffRefl"
/-- 演習10.2(2)：対称性。 -/
TheoremDoc TextII.evenDiffSymm as "TextII.evenDiffSymm"
/-- 演習10.2(3)：反対称性の反例。 -/
TheoremDoc TextII.evenDiffNotAntisymm as "TextII.evenDiffNotAntisymm"
/-- 演習10.2(4)：推移性。 -/
TheoremDoc TextII.evenDiffTrans as "TextII.evenDiffTrans"
