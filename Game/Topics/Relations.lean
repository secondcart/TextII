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

/-- 差が偶数となる関係：反射性。 -/
theorem evenDiffRefl : TextII.RelRefl TextII.evenDiff := by
  unfold TextII.RelRefl
  intro a
  unfold TextII.evenDiff
  refine ⟨0, ?_⟩
  ring

/-- 差が偶数となる関係：対称性。 -/
theorem evenDiffSymm : TextII.RelSymm TextII.evenDiff := by
  unfold TextII.RelSymm
  intro a b hab
  rcases hab with ⟨k, hk⟩
  unfold TextII.evenDiff
  refine ⟨-k, ?_⟩
  omega

/-- 差が偶数となる関係：反対称性の反例。 -/
theorem evenDiffNotAntisymm : ¬ TextII.RelAntisymm TextII.evenDiff := by
  intro h
  unfold TextII.RelAntisymm at h
  have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩
  have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩
  have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20
  norm_num at hbad

/-- 差が偶数となる関係：推移性。 -/
theorem evenDiffTrans : TextII.RelTrans TextII.evenDiff := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  unfold TextII.evenDiff
  refine ⟨k + l, ?_⟩
  omega

end TextII

/-- `TextII.lessPairs = {p : ℕ × ℕ | p.1 < p.2}` です。`change a < b` で `(a, b) ∈ TextII.lessPairs` を自然数の比較に直せます。 -/
DefinitionDoc TextII.lessPairs as "TextII.lessPairs"

/-- `TextII.smallSet = ({1, 2, 3} : Set ℕ)` です。`a ∈ TextII.smallSet` は、a がこの三つの自然数のどれかだという条件です。 -/
DefinitionDoc TextII.smallSet as "TextII.smallSet"

/-- `TextII.smallLess = {p | p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet ∧ p.1 < p.2}` です。`rcases h with ⟨ha, hb, hab⟩` で両成分の所属と大小関係を取り出せます。 -/
DefinitionDoc TextII.smallLess as "TextII.smallLess"

/-- 整数について `TextII.lessRel a b ↔ a < b` です。`unfold TextII.lessRel at h` で仮定 h を厳密な不等式に戻せます。 -/
DefinitionDoc TextII.lessRel as "TextII.lessRel"

/-- `TextII.relationOfSet S a b ↔ (a, b) ∈ S` です。順序対の集合 S から二項関係を作ります。`change (a, b) ∈ S` で所属の問題として扱えます。 -/
DefinitionDoc TextII.relationOfSet as "TextII.relationOfSet"

/-- `TextII.setOfRelation R = {p | R p.1 p.2}` です。`(a, b) ∈ TextII.setOfRelation R` がゴールなら、`change R a b` で関係の証明に移れます。 -/
DefinitionDoc TextII.setOfRelation as "TextII.setOfRelation"

/-- `TextII.RelRefl R ↔ ∀ a, R a a` です。反射性を示すときは `intro a` で任意の元を取り、同じ元を両方の引数に入れます。 -/
DefinitionDoc TextII.RelRefl as "TextII.RelRefl"

/-- `TextII.RelReflOn A R ↔ ∀ a ∈ A, R a a` です。`intro a ha` で `ha : a ∈ A` を仮定できます。型全体での反射性 h があれば `exact h a` が使えます。 -/
DefinitionDoc TextII.RelReflOn as "TextII.RelReflOn"

/-- `TextII.RelSymm R ↔ ∀ a b, R a b → R b a` です。対称性 h に片方向の証明 `hab : R a b` を渡すと、`h a b hab` が逆方向の証明になります。 -/
DefinitionDoc TextII.RelSymm as "TextII.RelSymm"

/-- `TextII.RelAntisymm R ↔ ∀ a b, R a b → R b a → a = b` です。反対称性 h に両方向の証明を渡すと、`h a b hab hba` で等号が得られます。 -/
DefinitionDoc TextII.RelAntisymm as "TextII.RelAntisymm"

/-- `TextII.RelTrans R ↔ ∀ a b c, R a b → R b c → R a c` です。推移性 h を使い、`h a b c hab hbc` で b を介した二つの関係をつなげます。 -/
DefinitionDoc TextII.RelTrans as "TextII.RelTrans"

/-- 自然数について `TextII.leRel a b ↔ a ≤ b` です。`unfold TextII.leRel` で等号を許す不等式に戻し、順序の定理を使えます。 -/
DefinitionDoc TextII.leRel as "TextII.leRel"

/-- 整数について `TextII.dvdRel a b ↔ ∃ k : ℤ, b = a * k` です。a が b を割り切るという条件です。`rcases hab with ⟨k, hk⟩` で倍率 k と等式 hk を取り出します。 -/
DefinitionDoc TextII.dvdRel as "TextII.dvdRel"

/-- 整数について `TextII.evenDiff a b ↔ ∃ k : ℤ, a - b = 2 * k` です。差が偶数であることを示すには、倍率 k を選び、`refine ⟨k, ?_⟩` で等式を残します。 -/
DefinitionDoc TextII.evenDiff as "TextII.evenDiff"

/-- `le_refl a : a ≤ a` です。`exact le_refl a` で、自分自身と比べたときに等号が成り立つ場合を示せます。 -/
TheoremDoc le_refl as "le_refl"

/-- 自然数について `Nat.le_succ n : n ≤ n + 1` です。`have h := Nat.le_succ n` で、次の自然数との大小関係を使えます。 -/
TheoremDoc Nat.le_succ as "Nat.le_succ"

/-- `le_antisymm : a ≤ b → b ≤ a → a = b` です。`exact le_antisymm hab hba` で両向きの不等式から等号を導きます。 -/
TheoremDoc le_antisymm as "le_antisymm"

/-- `le_trans : a ≤ b → b ≤ c → a ≤ c` です。`exact le_trans hab hbc` で中間の b を介して二つの不等式をつなげます。 -/
TheoremDoc le_trans as "le_trans"

/-- `TextII.dvdRelRefl : TextII.RelRefl TextII.dvdRel` です。`TextII.dvdRelRefl a` で、整数 a が自分自身を割り切ることを示せます。 -/
TheoremDoc TextII.dvdRelRefl as "TextII.dvdRelRefl"

/-- `TextII.dvdRelTrans : TextII.RelTrans TextII.dvdRel` です。整数について a が b を、b が c を割り切るとき、`TextII.dvdRelTrans a b c hab hbc` で a が c を割り切ることが従います。 -/
TheoremDoc TextII.dvdRelTrans as "TextII.dvdRelTrans"

/-- `TextII.dvdRelNotSymm : ¬ TextII.RelSymm TextII.dvdRel` です。整数の整除関係が対称だと仮定したら、`TextII.dvdRelNotSymm h` でその仮定 h から矛盾を導けます。 -/
TheoremDoc TextII.dvdRelNotSymm as "TextII.dvdRelNotSymm"

/-- `TextII.dvdRelNotAntisymm : ¬ TextII.RelAntisymm TextII.dvdRel` です。整数全体で互いに割り切る二数が必ず等しいという仮定 h は、`TextII.dvdRelNotAntisymm h` で否定できます。 -/
TheoremDoc TextII.dvdRelNotAntisymm as "TextII.dvdRelNotAntisymm"

/-- `TextII.evenDiffRefl : TextII.RelRefl TextII.evenDiff` です。`TextII.evenDiffRefl a` で整数 a とそれ自身の差が偶数だと示せます。 -/
TheoremDoc TextII.evenDiffRefl as "TextII.evenDiffRefl"

/-- `TextII.evenDiffSymm : TextII.RelSymm TextII.evenDiff` です。整数の差 `a - b` が偶数だという証明 hab から、`TextII.evenDiffSymm a b hab` で `b - a` も偶数だと分かります。 -/
TheoremDoc TextII.evenDiffSymm as "TextII.evenDiffSymm"

/-- `TextII.evenDiffNotAntisymm : ¬ TextII.RelAntisymm TextII.evenDiff` です。差が両向きに偶数なら二つの整数は等しいという仮定 h から、`TextII.evenDiffNotAntisymm h` で矛盾を導けます。 -/
TheoremDoc TextII.evenDiffNotAntisymm as "TextII.evenDiffNotAntisymm"

/-- `TextII.evenDiffTrans : TextII.RelTrans TextII.evenDiff` です。整数の差 `a - b` と `b - c` が偶数なら、`TextII.evenDiffTrans a b c hab hbc` で `a - c` も偶数だと示せます。 -/
TheoremDoc TextII.evenDiffTrans as "TextII.evenDiffTrans"
