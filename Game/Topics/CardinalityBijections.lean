import Game.Topics.FiniteInfinite

open Set

namespace TextII
set_option autoImplicit false

def SameSize (α β : Type*) : Prop := Nonempty (α ≃ β)

theorem sameSizeIffBijective {α β : Type*} : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f := by
  constructor
  intro h
  rcases h with ⟨e⟩
  exact ⟨e, e.bijective⟩
  intro h
  rcases h with ⟨f, hf⟩
  exact ⟨Equiv.ofBijective f hf⟩

theorem sameSizeRefl (α : Type*) : TextII.SameSize α α := by
  exact ⟨Equiv.refl α⟩

theorem sameSizeSymm {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

theorem sameSizeTrans {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  rcases hab with ⟨e⟩
  rcases hbc with ⟨d⟩
  exact ⟨e.trans d⟩

theorem cardEqToSize {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  refine ⟨(Fintype.equivFin α).trans ?_⟩
  rw [h]
  exact (Fintype.equivFin β).symm

theorem sameSizeIffCardEq {α β : Type*} [Fintype α] [Fintype β] : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β := by
  constructor
  intro h
  rcases h with ⟨e⟩
  exact Fintype.card_congr e
  intro h
  exact TextII.cardEqToSize h

def SizeLE (α β : Type*) : Prop := Nonempty (α ↪ β)

def SizeLT (α β : Type*) : Prop := SizeLE α β ∧ ¬ SameSize α β

def embeddingOfInj {α β : Type*} (f : α → β) (hf : Function.Injective f) : α ↪ β where
  toFun := f
  inj' := hf

theorem sizeLEOfInj {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  exact ⟨TextII.embeddingOfInj f hf⟩

def sbStage {α β : Type*} (f : α → β) (g : β → α) : ℕ → Set α
  | 0 => (Set.range g)ᶜ
  | n + 1 => (g ∘ f) '' sbStage f g n

def sbStar {α β : Type*} (f : α → β) (g : β → α) : Set α := ⋃ n : ℕ, sbStage f g n

theorem sbStarMem {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  change a ∈ (⋃ n : ℕ, TextII.sbStage f g n) ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n
  exact Set.mem_iUnion

theorem sbStarClosed {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩
  apply (TextII.sbStarMem f g (g (f a))).mpr
  refine ⟨n + 1, ?_⟩
  change g (f a) ∈ (g ∘ f) '' TextII.sbStage f g n
  exact ⟨a, hn, rfl⟩

theorem sbOutsideRange {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  classical
  by_contra hr
  apply ha
  apply (TextII.sbStarMem f g a).mpr
  refine ⟨0, ?_⟩
  exact hr

noncomputable def sbMap {α β : Type*} (f : α → β) (g : β → α) (a : α) : β := by
  classical
  exact if ha : a ∈ sbStar f g then f a else Classical.choose (sbOutsideRange f g a ha)

theorem sbInside {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  classical
  unfold TextII.sbMap
  rw [dif_pos ha]

theorem sbOutside {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  classical
  unfold TextII.sbMap
  rw [dif_neg ha]
  exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)

theorem sbBothInside {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∈ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  rw [TextII.sbInside f g a ha, TextII.sbInside f g b hb] at heq
  exact hf heq

theorem sbBothOutside {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∉ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  have h := congrArg g heq
  rw [TextII.sbOutside f g a ha, TextII.sbOutside f g b hb] at h
  exact h

theorem sbMixed {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) : TextII.sbMap f g a ≠ TextII.sbMap f g b := by
  intro heq
  rw [TextII.sbInside f g a ha] at heq
  have hab : g (f a) = b := (congrArg g heq).trans (TextII.sbOutside f g b hb)
  have hm := TextII.sbStarClosed f g a ha
  rw [hab] at hm
  exact hb hm

theorem sbInjective {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) : Function.Injective (TextII.sbMap f g) := by
  classical
  intro a b hab
  by_cases ha : a ∈ TextII.sbStar f g
  by_cases hb : b ∈ TextII.sbStar f g
  exact TextII.sbBothInside f g hf a b ha hb hab
  exact False.elim (TextII.sbMixed f g a b ha hb hab)
  by_cases hb : b ∈ TextII.sbStar f g
  exact False.elim (TextII.sbMixed f g b a hb ha hab.symm)
  exact TextII.sbBothOutside f g a b ha hb hab

theorem sbStepBackSucc {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  change g b ∈ (g ∘ f) '' TextII.sbStage f g n at hn
  rcases hn with ⟨a, ha, heq⟩
  refine ⟨a, ?_, ?_⟩
  exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩
  apply hg
  exact heq

theorem sbStepBack {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩
  cases n
  change g b ∉ Set.range g at hn
  exact False.elim (hn ⟨b, rfl⟩)
  exact TextII.sbStepBackSucc f g hg b _ hn

theorem sbSurjInside {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩
  refine ⟨a, ?_⟩
  rw [TextII.sbInside f g a ha]
  exact heq

theorem sbSurjOutside {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  refine ⟨g b, ?_⟩
  apply hg
  exact TextII.sbOutside f g (g b) hb

theorem sbSurjective {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  classical
  intro b
  by_cases hb : g b ∈ TextII.sbStar f g
  exact TextII.sbSurjInside f g hg b hb
  exact TextII.sbSurjOutside f g hg b hb

theorem schroederBernstein {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  refine ⟨TextII.sbMap f g, ?_, ?_⟩
  exact TextII.sbInjective f g hf
  exact TextII.sbSurjective f g hg

theorem succStageZero : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  apply Set.ext
  intro a
  change (¬ ∃ b : ℕ, Nat.succ b = a) ↔ a = 0
  constructor
  intro h
  by_contra hn
  apply h
  exact ⟨a - 1, by omega⟩
  intro h ha
  rcases ha with ⟨b, hb⟩
  omega

theorem succStageStep (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  apply Set.ext
  intro a
  change (∃ x ∈ TextII.sbStage Nat.succ Nat.succ n, Nat.succ (Nat.succ x) = a) ↔ a = 2 * (n + 1)
  rw [ih]
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  have hx' : x = 2 * n := Set.mem_singleton_iff.mp hx
  omega
  intro ha
  refine ⟨2 * n, ?_, ?_⟩
  exact Set.mem_singleton_iff.mpr rfl
  omega

theorem succStageExample (n : ℕ) : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  exact Nat.rec (motive := fun k => TextII.sbStage Nat.succ Nat.succ k = ({2 * k} : Set ℕ)) TextII.succStageZero TextII.succStageStep n

theorem succStarEven (a : ℕ) : a ∈ TextII.sbStar Nat.succ Nat.succ ↔ ∃ n : ℕ, a = 2 * n := by
  constructor
  intro ha
  rcases (TextII.sbStarMem Nat.succ Nat.succ a).mp ha with ⟨n, hn⟩
  rw [TextII.succStageExample n] at hn
  exact ⟨n, Set.mem_singleton_iff.mp hn⟩
  intro h
  rcases h with ⟨n, hn⟩
  apply (TextII.sbStarMem Nat.succ Nat.succ a).mpr
  refine ⟨n, ?_⟩
  rw [TextII.succStageExample n]
  exact Set.mem_singleton_iff.mpr hn

theorem succOddOutside (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  intro h
  rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩
  omega

theorem succPairSwap (n : ℕ) : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n := by
  have he : 2 * n ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * n)).mpr ⟨n, rfl⟩
  have ho := TextII.succOddOutside n
  constructor
  exact TextII.sbInside Nat.succ Nat.succ (2 * n) he
  have h := TextII.sbOutside Nat.succ Nat.succ (2 * n + 1) ho
  omega

abbrev HalfInterval := Set.Ico (0 : ℝ) 1

abbrev ClosedInterval := Set.Icc (0 : ℝ) 1

def halfToClosed (x : HalfInterval) : ClosedInterval := ⟨x.val, ⟨x.property.1, le_of_lt x.property.2⟩⟩

theorem halfToClosedInj : Function.Injective TextII.halfToClosed := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun x : TextII.ClosedInterval => x.val) hab

theorem closedHalfBounds (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  constructor
  linarith [x.property.1]
  linarith [x.property.2]

noncomputable def closedToHalf (x : ClosedInterval) : HalfInterval := ⟨x.val / 2, closedHalfBounds x⟩

theorem closedToHalfInj : Function.Injective TextII.closedToHalf := by
  intro a b hab
  have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab
  apply Subtype.ext
  change a.val = b.val
  linarith

theorem intervalSameSize : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  rcases TextII.schroederBernstein TextII.halfToClosed TextII.closedToHalf TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩
  exact ⟨Equiv.ofBijective h hh⟩

theorem sizeLERefl (α : Type*) : TextII.SizeLE α α := by
  apply TextII.sizeLEOfInj (id : α → α)
  intro a b h
  exact h

theorem sizeLETrans {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  rcases hab with ⟨f⟩
  rcases hbc with ⟨g⟩
  apply TextII.sizeLEOfInj (g ∘ f)
  exact TextII.compInjective f g f.injective g.injective

theorem sizeLEAntisymm {α β : Type*} (hab : TextII.SizeLE α β) (hba : TextII.SizeLE β α) : TextII.SameSize α β := by
  rcases hab with ⟨f⟩
  rcases hba with ⟨g⟩
  rcases TextII.schroederBernstein f g f.injective g.injective with ⟨h, hh⟩
  exact ⟨Equiv.ofBijective h hh⟩

theorem sameSizeToLE {α β : Type*} (h : TextII.SameSize α β) : TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  rcases h with ⟨e⟩
  constructor
  exact TextII.sizeLEOfInj e e.injective
  exact TextII.sizeLEOfInj e.symm e.symm.injective

theorem sizeIffMutual {α β : Type*} : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  constructor
  exact TextII.sameSizeToLE
  intro h
  exact TextII.sizeLEAntisymm h.1 h.2

def finInclude {m n : ℕ} (h : m ≤ n) (i : Fin m) : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt h⟩

theorem finIncludeInj {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  intro a b hab
  apply Fin.ext
  exact congrArg (fun x : Fin n => x.val) hab

theorem cardLEToSize {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  apply TextII.sizeLEOfInj (fun a : α => (Fintype.equivFin β).symm (TextII.finInclude h (Fintype.equivFin α a)))
  intro a b hab
  apply (Fintype.equivFin α).injective
  apply TextII.finIncludeInj h
  apply (Fintype.equivFin β).symm.injective
  exact hab

theorem sizeLEIffCardLE {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β := by
  constructor
  intro h
  rcases h with ⟨f⟩
  exact Fintype.card_le_of_injective f f.injective
  intro h
  exact TextII.cardLEToSize h

theorem sizeLTIffCardLT {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  unfold TextII.SizeLT
  rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]
  omega

def posToInt (n : PosNat) : ℤ := n.val

theorem posToIntInj : Function.Injective TextII.posToInt := by
  intro a b hab
  apply Subtype.ext
  change (a.val : ℤ) = (b.val : ℤ) at hab
  omega

def intCode (z : ℤ) : ℤ := if 0 ≤ z then 2 * z + 1 else -2 * z

theorem intCodePos (z : ℤ) : 0 < TextII.intCode z := by
  by_cases hz : 0 ≤ z
  unfold TextII.intCode
  rw [if_pos hz]
  omega
  unfold TextII.intCode
  rw [if_neg hz]
  omega

theorem intCodeInj : Function.Injective TextII.intCode := by
  intro a b hab
  by_cases ha : 0 ≤ a
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, if_pos ha, if_pos hb] at hab
  omega
  simp only [TextII.intCode, if_pos ha, if_neg hb] at hab
  omega
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, if_neg ha, if_pos hb] at hab
  omega
  simp only [TextII.intCode, if_neg ha, if_neg hb] at hab
  omega

theorem intCodeCast (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))

theorem intCodeNatPos (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  have hp := TextII.intCodePos z
  have hc := TextII.intCodeCast z
  omega

def intToPos (z : ℤ) : PosNat := ⟨(intCode z).toNat, intCodeNatPos z⟩

theorem intToPosCast (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  change ((TextII.intCode z).toNat : ℤ) = TextII.intCode z
  exact TextII.intCodeCast z

theorem intToPosInj : Function.Injective TextII.intToPos := by
  intro a b hab
  have h := congrArg (fun x : TextII.PosNat => (x.val : ℤ)) hab
  change ((TextII.intToPos a).val : ℤ) = ((TextII.intToPos b).val : ℤ) at h
  rw [TextII.intToPosCast a, TextII.intToPosCast b] at h
  exact TextII.intCodeInj h

theorem exercise18_5 : TextII.SameSize TextII.PosNat ℤ := by
  apply TextII.sizeLEAntisymm
  exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj
  exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj

end TextII

/-- 同じ濃度とは全単射が存在すること。 -/
DefinitionDoc TextII.SameSize as "TextII.SameSize"
/-- 濃度が以下とは単射が存在すること。 -/
DefinitionDoc TextII.SizeLE as "TextII.SizeLE"
/-- 濃度が真に小さいとは以下かつ同じ濃度ではないこと。 -/
DefinitionDoc TextII.SizeLT as "TextII.SizeLT"
/-- 写像と単射性の証明を Embedding にまとめる。 -/
DefinitionDoc TextII.embeddingOfInj as "TextII.embeddingOfInj"
/-- A₀ は g の像の補集合、Aₙ₊₁ は合成写像による Aₙ の像。 -/
DefinitionDoc TextII.sbStage as "TextII.sbStage"
/-- 集合族のすべての段階の和集合。 -/
DefinitionDoc TextII.sbStar as "TextII.sbStar"
/-- A* の中では f、外では g の原像を選ぶ非計算的な写像。 -/
DefinitionDoc TextII.sbMap as "TextII.sbMap"
/-- 半開区間 [0,1) を部分型として扱う。 -/
DefinitionDoc TextII.HalfInterval as "TextII.HalfInterval"
/-- 閉区間 [0,1] を部分型として扱う。 -/
DefinitionDoc TextII.ClosedInterval as "TextII.ClosedInterval"
/-- 半開区間から閉区間への包含写像。 -/
DefinitionDoc TextII.halfToClosed as "TextII.halfToClosed"
/-- 閉区間から半開区間への縮小写像。 -/
DefinitionDoc TextII.closedToHalf as "TextII.closedToHalf"
/-- 番号の値を変えず、より大きな有限型へ送る写像。 -/
DefinitionDoc TextII.finInclude as "TextII.finInclude"
/-- 正の自然数の値を整数へ変換する。 -/
DefinitionDoc TextII.posToInt as "TextII.posToInt"
/-- 非負整数は奇数、負整数は正の偶数へ送る。 -/
DefinitionDoc TextII.intCode as "TextII.intCode"
/-- 整数の符号化を正の自然数へ送る。 -/
DefinitionDoc TextII.intToPos as "TextII.intToPos"
/-- Equiv は写像と逆写像を持つ構造です。Nonempty はそのような構造が存在することを主張します。 -/
TheoremDoc TextII.sameSizeIffBijective as "TextII.sameSizeIffBijective"
/-- 恒等写像は全単射です。Equiv.refl は恒等写像を全単射としてまとめたものです。 -/
TheoremDoc TextII.sameSizeRefl as "TextII.sameSizeRefl"
/-- 全単射の逆写像も全単射です。 -/
TheoremDoc TextII.sameSizeSymm as "TextII.sameSizeSymm"
/-- 二つの全単射を合成すると全単射です。e.trans d は d を e の後に適用します。 -/
TheoremDoc TextII.sameSizeTrans as "TextII.sameSizeTrans"
/-- 同じ個数の番号への全単射を使います。番号の個数を等号で書き換えてから、β への逆向きの全単射を作ります。 -/
TheoremDoc TextII.cardEqToSize as "TextII.cardEqToSize"
/-- 前回の要素数の一意性と今回の濃度の一致を結び付けます。 -/
TheoremDoc TextII.sameSizeIffCardEq as "TextII.sameSizeIffCardEq"
/-- α ↪ β は写像と単射性の証明を持つ型です。全射性は要求されません。 -/
TheoremDoc TextII.sizeLEOfInj as "TextII.sizeLEOfInj"
/-- A* の元は少なくとも一つの段階に所属します。第8回の集合族を復習します。 -/
TheoremDoc TextII.sbStarMem as "TextII.sbStarMem"
/-- 所属する段階 n を取り出し、次の段階 n+1 に移ることを証明します。 -/
TheoremDoc TextII.sbStarClosed as "TextII.sbStarClosed"
/-- A₀ は A* の一部です。g の像に属さないと仮定すると A₀ に属するので矛盾します。 -/
TheoremDoc TextII.sbOutsideRange as "TextII.sbOutsideRange"
/-- 証明に依存する if の真の場合を展開する。 -/
TheoremDoc dif_pos as "dif_pos"
/-- 証明に依存する if の偽の場合を展開する。 -/
TheoremDoc dif_neg as "dif_neg"
/-- if ha : P then ... else ... は分岐内で条件の証明を利用できます。真の場合には dif_pos を使います。 -/
TheoremDoc TextII.sbInside as "TextII.sbInside"
/-- 偽の場合は g の原像を選びます。Classical.choose_spec により原像が条件を満たすことを得ます。 -/
TheoremDoc TextII.sbOutside as "TextII.sbOutside"
/-- 両方が A* の中にある場合、f の単射性で入力を区別できます。 -/
TheoremDoc TextII.sbBothInside as "TextII.sbBothInside"
/-- 両方が A* の外なら、両辺に g を適用すると元の入力に戻ります。ここでは g の単射性は不要です。 -/
TheoremDoc TextII.sbBothOutside as "TextII.sbBothOutside"
/-- A* が合成写像について閉じているからこそ、異なる分岐の出力が一致することはありません。 -/
TheoremDoc TextII.sbMixed as "TextII.sbMixed"
/-- 二つの入力が A* に属するかで四通りに分けます。既に証明した三つの補助定理を組み合わせます。 -/
TheoremDoc TextII.sbInjective as "TextII.sbInjective"
/-- g(b) が後続段階に属するとき、g の単射性から f(a)=b となる元を取り出せます。 -/
TheoremDoc TextII.sbStepBackSucc as "TextII.sbStepBackSucc"
/-- g(b) は g の像なので A₀ には属せません。段階が0か後続かで場合分けし、前問の定理を使います。 -/
TheoremDoc TextII.sbStepBack as "TextII.sbStepBack"
/-- 一つ前の段階から得られる a を証人とします。 -/
TheoremDoc TextII.sbSurjInside as "TextII.sbSurjInside"
/-- 外側では a=g(b) が原像です。g の単射性で目的の等号を得ます。 -/
TheoremDoc TextII.sbSurjOutside as "TextII.sbSurjOutside"
/-- g(b) が A* に属するかどうかで、二種類の証人を使い分けます。 -/
TheoremDoc TextII.sbSurjective as "TextII.sbSurjective"
/-- 構成した写像の単射性と全射性を組み合わせます。既存の Schröder–Bernstein の定理を使わず、集合族から証明しました。 -/
TheoremDoc TextII.schroederBernstein as "TextII.schroederBernstein"
/-- Lean の自然数は0始まりです。教科書の正の自然数の例を1だけずらしています。 -/
TheoremDoc TextII.succStageZero as "TextII.succStageZero"
/-- Aₙ が2nだけからなると仮定し、二回後続写像を適用した集合を求めます。 -/
TheoremDoc TextII.succStageStep as "TextII.succStageStep"
/-- 基底と帰納段階を Nat.rec に渡します。各段階が偶数2nだけからなることを証明します。 -/
TheoremDoc TextII.succStageExample as "TextII.succStageExample"
/-- 各段階が2nの一点集合であるため、その和集合は偶数全体です。 -/
TheoremDoc TextII.succStarEven as "TextII.succStarEven"
/-- 教科書では1と2、3と4を交換します。0始まりの Lean では2nと2n+1が交換されます。 -/
TheoremDoc TextII.succPairSwap as "TextII.succPairSwap"
/-- 半開区間の元は閉区間にも属します。包含写像の等号は値の等号を与えます。 -/
TheoremDoc TextII.halfToClosedInj as "TextII.halfToClosedInj"
/-- 閉区間の元を2で割ると0以上1未満になります。 -/
TheoremDoc TextII.closedHalfBounds as "TextII.closedHalfBounds"
/-- 2で割った値が等しければ元の値が等しいことを利用します。 -/
TheoremDoc TextII.closedToHalfInj as "TextII.closedToHalfInj"
/-- 二方向の単射を構成したので定理18.3を適用できます。真部分集合でも濃度が等しいことがあります。 -/
TheoremDoc TextII.intervalSameSize as "TextII.intervalSameSize"
/-- 恒等写像の単射性を利用します。 -/
TheoremDoc TextII.sizeLERefl as "TextII.sizeLERefl"
/-- 二つの単射を合成することで、濃度の大小の推移性を示します。 -/
TheoremDoc TextII.sizeLETrans as "TextII.sizeLETrans"
/-- 二方向の単射から得られるのは集合の等号ではなく、濃度の一致です。 -/
TheoremDoc TextII.sizeLEAntisymm as "TextII.sizeLEAntisymm"
/-- 全単射自身と逆写像はいずれも単射です。 -/
TheoremDoc TextII.sameSizeToLE as "TextII.sameSizeToLE"
/-- Schröder–Bernsteinの定理と逆方向を組み合わせます。 -/
TheoremDoc TextII.sizeIffMutual as "TextII.sizeIffMutual"
/-- m≤n なら Fin m の元は同じ番号で Fin n に送れます。 -/
TheoremDoc TextII.finIncludeInj as "TextII.finIncludeInj"
/-- α の番号付け、番号の包含写像、β の番号付けの逆を合成します。 -/
TheoremDoc TextII.cardLEToSize as "TextII.cardLEToSize"
/-- 有限型では濃度の大小は要素数の大小と一致します。 -/
TheoremDoc TextII.sizeLEIffCardLE as "TextII.sizeLEIffCardLE"
/-- 濃度が真に小さいとは以下であり、同じ濃度ではないことです。 -/
TheoremDoc TextII.sizeLTIffCardLT as "TextII.sizeLTIffCardLT"
/-- 第4回で導入した PosNat を再利用します。自然数を整数へ変換しても異なる値は同一視されません。 -/
TheoremDoc TextII.posToIntInj as "TextII.posToIntInj"
/-- 通常の if の条件が成立するとき真の分岐を選ぶ。 -/
TheoremDoc if_pos as "if_pos"
/-- 通常の if の条件が不成立のとき偽の分岐を選ぶ。 -/
TheoremDoc if_neg as "if_neg"
/-- 非負整数は2z+1、負整数は-2zに送ります。どちらも正の整数になります。 -/
TheoremDoc TextII.intCodePos as "TextII.intCodePos"
/-- 同符号なら線形等式から入力の一致を導き、異符号なら奇数と偶数の一致から矛盾を導きます。 -/
TheoremDoc TextII.intCodeInj as "TextII.intCodeInj"
/-- 非負整数を自然数に変換して整数へ戻すと元の値になる。 -/
TheoremDoc Int.toNat_of_nonneg as "Int.toNat_of_nonneg"
/-- Int.toNat は負の整数に適用すると0になります。今回は符号化した値が正なので元に戻せます。 -/
TheoremDoc TextII.intCodeCast as "TextII.intCodeCast"
/-- 正の整数を自然数に変換しても値が正であることを示し、PosNat を構成する準備をします。 -/
TheoremDoc TextII.intCodeNatPos as "TextII.intCodeNatPos"
/-- PosNat と整数の間の型変換を補助定理としてまとめます。 -/
TheoremDoc TextII.intToPosCast as "TextII.intToPosCast"
/-- 符号化自体の単射性と、自然数への変換によって情報が失われないことを組み合わせます。 -/
TheoremDoc TextII.intToPosInj as "TextII.intToPosInj"
/-- 二方向の単射から濃度の一致を導きます。教科書の指定通り Schröder–Bernstein の定理を利用します。 -/
TheoremDoc TextII.exercise18_5 as "TextII.exercise18_5"
/-- 奇数は後続写像の集合族の和集合に属さない。 -/
TheoremDoc TextII.succOddOutside as "TextII.succOddOutside"
