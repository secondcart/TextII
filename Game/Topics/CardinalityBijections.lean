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
  exact Set.mem_iUnion

theorem sbStarClosed {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩
  apply (TextII.sbStarMem f g (g (f a))).mpr
  refine ⟨n + 1, ?_⟩
  exact ⟨a, hn, rfl⟩

theorem sbOutsideRange {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  by_contra hr
  apply ha
  apply (TextII.sbStarMem f g a).mpr
  refine ⟨0, ?_⟩
  exact hr

noncomputable def sbMap {α β : Type*} (f : α → β) (g : β → α) (a : α) : β := by
  classical
  exact if ha : a ∈ sbStar f g then f a else Classical.choose (sbOutsideRange f g a ha)

theorem sbInside {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  unfold TextII.sbMap
  rw [dite_eq_left ha]

theorem sbOutside {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  unfold TextII.sbMap
  rw [dite_eq_right ha]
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
  intro a b hab
  by_cases ha : a ∈ TextII.sbStar f g
  by_cases hb : b ∈ TextII.sbStar f g
  exact TextII.sbBothInside f g hf a b ha hb hab
  exact False.elim (TextII.sbMixed f g a b ha hb hab)
  by_cases hb : b ∈ TextII.sbStar f g
  exact False.elim (TextII.sbMixed f g b a hb ha hab.symm)
  exact TextII.sbBothOutside f g a b ha hb hab

theorem sbStepBackSucc {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  rcases hn with ⟨a, ha, heq⟩
  refine ⟨a, ?_, ?_⟩
  exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩
  apply hg
  exact heq

theorem sbStepBack {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩
  cases n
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
  intro b
  by_cases hb : g b ∈ TextII.sbStar f g
  exact TextII.sbSurjInside f g hg b hb
  exact TextII.sbSurjOutside f g hg b hb

theorem schroederBernstein {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  refine ⟨TextII.sbMap f g, ?_, ?_⟩
  exact TextII.sbInjective f g hf
  exact TextII.sbSurjective f g hg

theorem succStageZero : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  ext a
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
  ext a
  simp only [TextII.sbStage, Set.mem_image, Set.mem_singleton_iff, Function.comp_apply]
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
  revert n
  apply TextII.natInduction
  exact TextII.succStageZero
  exact TextII.succStageStep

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
  have heq := congrArg Subtype.val hab
  apply Subtype.ext
  exact heq

theorem closedHalfBounds (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  constructor
  linarith [x.property.1]
  linarith [x.property.2]

noncomputable def closedToHalf (x : ClosedInterval) : HalfInterval := ⟨x.val / 2, closedHalfBounds x⟩

theorem closedToHalfInj : Function.Injective TextII.closedToHalf := by
  intro a b hab
  have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab
  apply Subtype.ext
  linarith

theorem intervalSameSize : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  rcases TextII.schroederBernstein _ _ TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩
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
  have heq := congrArg Fin.val hab
  apply Fin.ext
  exact heq

theorem cardLEToSize {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  apply TextII.sizeLEOfInj ((Fintype.equivFin β).symm ∘ TextII.finInclude h ∘ Fintype.equivFin α)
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
  rw [ite_eq_left hz]
  omega
  unfold TextII.intCode
  rw [ite_eq_right hz]
  omega

theorem intCodeInj : Function.Injective TextII.intCode := by
  intro a b hab
  by_cases ha : 0 ≤ a
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, ite_eq_left ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intCode, ite_eq_left ha, ite_eq_right hb] at hab
  omega
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, ite_eq_right ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intCode, ite_eq_right ha, ite_eq_right hb] at hab
  omega

theorem intCodeCast (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))

theorem intCodeNatPos (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  have hp := TextII.intCodePos z
  have hc := TextII.intCodeCast z
  omega

def intToPos (z : ℤ) : PosNat := ⟨(intCode z).toNat, intCodeNatPos z⟩

theorem intToPosCast (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  exact TextII.intCodeCast z

theorem intToPosInj : Function.Injective TextII.intToPos := by
  intro a b hab
  have h := congrArg TextII.posToInt hab
  unfold TextII.posToInt at h
  rw [TextII.intToPosCast a, TextII.intToPosCast b] at h
  exact TextII.intCodeInj h

theorem posNatSameSizeInt : TextII.SameSize TextII.PosNat ℤ := by
  apply TextII.sizeLEAntisymm
  exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj
  exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj

end TextII

/--
`TextII.SameSize α β = Nonempty (α ≃ β)`

二つの型の濃度が同じとは、逆写像を備えた対応が存在することです。`rcases h with ⟨e⟩` で対応を取り出し、`e.symm` で逆向きに使えます。
-/
DefinitionDoc TextII.SameSize as "TextII.SameSize"

/--
`TextII.SizeLE α β = Nonempty (α ↪ β)`

左の型から右の型への単射があれば十分です。`rcases h with ⟨e⟩` の後は、`e.injective` が単射性です。
-/
DefinitionDoc TextII.SizeLE as "TextII.SizeLE"

/--
`TextII.SizeLT α β = (TextII.SizeLE α β ∧ ¬ TextII.SameSize α β)`

単射で左から右に送れても、全単射は存在しないという条件です。`h.1` で比較を取り出し、`h.2` に濃度の一致を渡すと矛盾します。
-/
DefinitionDoc TextII.SizeLT as "TextII.SizeLT"

/--
`TextII.embeddingOfInj f hf : α ↪ β`

`f : α → β` と `hf : Function.Injective f` から埋め込みを作ります。`TextII.embeddingOfInj f hf a` の値は `f a` です。
-/
DefinitionDoc TextII.embeddingOfInj as "TextII.embeddingOfInj"

/--
`TextII.sbStage f g 0 = (Set.range g)ᶜ`

最初の集合は g で届かない点全体です。以後は `TextII.sbStage f g (n + 1) = (g ∘ f) '' TextII.sbStage f g n` と定めます。`simp only [TextII.sbStage]` で段階を開けます。
-/
DefinitionDoc TextII.sbStage as "TextII.sbStage"

/--
`TextII.sbStar f g = ⋃ n : ℕ, TextII.sbStage f g n`

すべての段階を合わせた集合 `A*` です。`(TextII.sbStarMem f g a).mp ha` は a が現れる段階の存在を与えます。
-/
DefinitionDoc TextII.sbStar as "TextII.sbStar"

/--
`TextII.sbMap f g a = if ha : a ∈ TextII.sbStar f g then f a else Classical.choose (TextII.sbOutsideRange f g a ha)`

`A*` の中では f で送り、外では g による原像を一つ選びます。前者の値は `TextII.sbInside` で、後者に g を作用させた値は `TextII.sbOutside` で書き換えます。分岐と選択には古典論理を使います。
-/
DefinitionDoc TextII.sbMap as "TextII.sbMap"

/--
`TextII.HalfInterval = Set.Ico (0 : ℝ) 1`

半開区間 `[0, 1)` です。`x : TextII.HalfInterval` なら `x.property.1` が下端の条件、`x.property.2` が `x.val < 1` の証明です。
-/
DefinitionDoc TextII.HalfInterval as "TextII.HalfInterval"

/--
`TextII.ClosedInterval = Set.Icc (0 : ℝ) 1`

閉区間 `[0, 1]` です。元 x について `x.property.2 : x.val ≤ 1` が得られ、右端も含みます。
-/
DefinitionDoc TextII.ClosedInterval as "TextII.ClosedInterval"

/--
`TextII.halfToClosed x : TextII.ClosedInterval`

`x : TextII.HalfInterval` の値を保ったまま `[0, 1]` に移します。`(TextII.halfToClosed x).val = x.val` は `rfl` で示せます。
-/
DefinitionDoc TextII.halfToClosed as "TextII.halfToClosed"

/--
`TextII.closedToHalf x : TextII.HalfInterval`

`x : TextII.ClosedInterval` を半分にします。`(TextII.closedToHalf x).val = x.val / 2` で、値が半開区間に収まることは `TextII.closedHalfBounds x` が保証します。
-/
DefinitionDoc TextII.closedToHalf as "TextII.closedToHalf"

/--
`Fin.val i : ℕ`

`i : Fin n` から自然数の番号 `i.val` を取り出します。`have heq := congrArg Fin.val hab` とすると、等式 `hab` に現れる二つの番号の値を比較できます。
-/
DefinitionDoc Fin.val as "Fin.val"

/--
`TextII.finInclude h i : Fin n`

`h : m ≤ n` と `i : Fin m` に対し、番号をそのまま `Fin n` に移します。`(TextII.finInclude h i).val = i.val` です。
-/
DefinitionDoc TextII.finInclude as "TextII.finInclude"

/--
`TextII.posToInt n = (n.val : ℤ)`

`n : TextII.PosNat` の自然数の値を整数に変換します。`congrArg TextII.posToInt h` で正の自然数どうしの等式から整数の等式を得ます。
-/
DefinitionDoc TextII.posToInt as "TextII.posToInt"

/--
`TextII.intCode z = if 0 ≤ z then 2 * z + 1 else -2 * z`

非負整数に正の奇数、負整数に正の偶数を割り当てます。`unfold TextII.intCode` の後、`hz : 0 ≤ z` があれば `rw [ite_eq_left hz]` とできます。
-/
DefinitionDoc TextII.intCode as "TextII.intCode"

/--
`TextII.intToPos z = ⟨(TextII.intCode z).toNat, TextII.intCodeNatPos z⟩`

整数の符号を正の自然数としてまとめます。`TextII.intToPosCast z` を使うと、整数に読み戻した値を `TextII.intCode z` に置き換えられます。
-/
DefinitionDoc TextII.intToPos as "TextII.intToPos"

/--
`TextII.sameSizeIffBijective : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f`

`.mp` は逆写像付きの対応から写像と全単射性の存在を導きます。`.mpr` は `Equiv.ofBijective` で逆写像を構成し、濃度の一致に戻します。
-/
TheoremDoc TextII.sameSizeIffBijective as "TextII.sameSizeIffBijective"

/--
`TextII.sameSizeRefl α : TextII.SameSize α α`

自分自身との対応には恒等写像を使えます。`exact TextII.sameSizeRefl α` で濃度の一致を示せます。
-/
TheoremDoc TextII.sameSizeRefl as "TextII.sameSizeRefl"

/--
`TextII.sameSizeSymm : TextII.SameSize α β → TextII.SameSize β α`

対応を逆向きにしても全単射です。`TextII.sameSizeSymm h` で比較する型の順序を入れ替えます。
-/
TheoremDoc TextII.sameSizeSymm as "TextII.sameSizeSymm"

/--
`TextII.sameSizeTrans : TextII.SameSize α β → TextII.SameSize β γ → TextII.SameSize α γ`

中間の型が共通なら `TextII.sameSizeTrans hab hbc` で対応をつなげます。実際の全単射の合成は `e.trans d` です。
-/
TheoremDoc TextII.sameSizeTrans as "TextII.sameSizeTrans"

/--
`TextII.cardEqToSize : Fintype.card α = Fintype.card β → TextII.SameSize α β`

`[Fintype α] [Fintype β]` のもとで、`apply TextII.cardEqToSize` は二つの型を同じ個数の番号で結ぶための等式を求めます。
-/
TheoremDoc TextII.cardEqToSize as "TextII.cardEqToSize"

/--
`TextII.sameSizeIffCardEq : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β`

`[Fintype α] [Fintype β]` があれば、`rw [TextII.sameSizeIffCardEq]` で濃度の一致を自然数の等式に直せます。
-/
TheoremDoc TextII.sameSizeIffCardEq as "TextII.sameSizeIffCardEq"

/--
`TextII.sizeLEOfInj f : Function.Injective f → TextII.SizeLE α β`

`f : α → β` が決まっているとき、`apply TextII.sizeLEOfInj f` で比較を f の単射性に帰着できます。
-/
TheoremDoc TextII.sizeLEOfInj as "TextII.sizeLEOfInj"

/--
`TextII.sbStarMem f g a : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n`

`.mp` で所属する段階を取り出します。`.mpr ⟨n, hn⟩` なら第 n 段階への所属から和集合への所属を示せます。
-/
TheoremDoc TextII.sbStarMem as "TextII.sbStarMem"

/--
`TextII.sbStarClosed f g a : a ∈ TextII.sbStar f g → g (f a) ∈ TextII.sbStar f g`

`TextII.sbStarClosed f g a ha` で一往復後の所属を得ます。外側の元 b と `g (f a)` が等しいとき、書き換えると矛盾します。
-/
TheoremDoc TextII.sbStarClosed as "TextII.sbStarClosed"

/--
`TextII.sbOutsideRange f g a : a ∉ TextII.sbStar f g → ∃ b : β, g b = a`

外側の点には g による原像があります。`rcases TextII.sbOutsideRange f g a ha with ⟨b, hb⟩` で原像とその等式を取り出します。
-/
TheoremDoc TextII.sbOutsideRange as "TextII.sbOutsideRange"

/--
`dite_eq_left hp : dite p t e = t hp`

`[Decidable p]` と `hp : p` があるとき、`rw [dite_eq_left hp]` は条件の証明を使う `if h : p then … else …` の真の枝を残し、そこに `hp` を渡します。
-/
TheoremDoc dite_eq_left as "dite_eq_left"

/--
`dite_eq_right hn : dite p t e = e hn`

`[Decidable p]` と `hn : ¬ p` があるとき、`rw [dite_eq_right hn]` は偽の枝に `hn` を渡します。例えば外側の点の原像を選ぶ式が残ります。
-/
TheoremDoc dite_eq_right as "dite_eq_right"

/--
`TextII.sbInside f g a : a ∈ TextII.sbStar f g → TextII.sbMap f g a = f a`

内側の元には `rw [TextII.sbInside f g a ha]` を使います。等式が f の値の比較になり、単射性が使えます。
-/
TheoremDoc TextII.sbInside as "TextII.sbInside"

/--
`TextII.sbOutside f g a : a ∉ TextII.sbStar f g → g (TextII.sbMap f g a) = a`

外側では出力を g で戻せます。`rw [TextII.sbOutside f g a ha]` には g の単射性は不要です。
-/
TheoremDoc TextII.sbOutside as "TextII.sbOutside"

/--
`TextII.sbBothInside f g : Function.Injective f → ∀ a b, a ∈ TextII.sbStar f g → b ∈ TextII.sbStar f g → TextII.sbMap f g a = TextII.sbMap f g b → a = b`

両方が内側なら f の単射性 `hf` で十分です。`TextII.sbBothInside f g hf a b ha hb hab` に二つの所属と出力の等式を渡します。
-/
TheoremDoc TextII.sbBothInside as "TextII.sbBothInside"

/--
`TextII.sbBothOutside f g a b : a ∉ TextII.sbStar f g → b ∉ TextII.sbStar f g → TextII.sbMap f g a = TextII.sbMap f g b → a = b`

二つの出力に g を作用させると元の入力に戻ります。`TextII.sbBothOutside f g a b ha hb hab` はこの復元だけで入力の等式を導きます。
-/
TheoremDoc TextII.sbBothOutside as "TextII.sbBothOutside"

/--
`TextII.sbMixed f g a b : a ∈ TextII.sbStar f g → b ∉ TextII.sbStar f g → TextII.sbMap f g a ≠ TextII.sbMap f g b`

内側を先にして `TextII.sbMixed f g a b ha hb` と書きます。入力の順が逆なら、出力の等式も `hab.symm` で反転します。
-/
TheoremDoc TextII.sbMixed as "TextII.sbMixed"

/--
`TextII.sbInjective f g : Function.Injective f → Function.Injective (TextII.sbMap f g)`

`TextII.sbInjective f g hf` で構成した写像の単射性を得ます。外側の値は g で戻せるので、ここで必要な単射性は f のものだけです。
-/
TheoremDoc TextII.sbInjective as "TextII.sbInjective"

/--
`TextII.sbStepBackSucc f g : Function.Injective g → ∀ b n, g b ∈ TextII.sbStage f g (n + 1) → ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b`

後続段階への所属 `hn` があれば、`TextII.sbStepBackSucc f g hg b n hn` で一つ前の段階から b の原像を得ます。
-/
TheoremDoc TextII.sbStepBackSucc as "TextII.sbStepBackSucc"

/--
`TextII.sbStepBack f g : Function.Injective g → ∀ b, g b ∈ TextII.sbStar f g → ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b`

`TextII.sbStepBack f g hg b hb` は段階の番号が分からなくても使えます。`g b` は g の像に入るので第 0 段階を除外できます。
-/
TheoremDoc TextII.sbStepBack as "TextII.sbStepBack"

/--
`TextII.sbSurjInside f g : Function.Injective g → ∀ b, g b ∈ TextII.sbStar f g → ∃ a : α, TextII.sbMap f g a = b`

`g b` が内側なら、`TextII.sbSurjInside f g hg b hb` で f による原像を構成した写像の原像として使えます。
-/
TheoremDoc TextII.sbSurjInside as "TextII.sbSurjInside"

/--
`TextII.sbSurjOutside f g : Function.Injective g → ∀ b, g b ∉ TextII.sbStar f g → ∃ a : α, TextII.sbMap f g a = b`

`g b` が外側なら、`TextII.sbSurjOutside f g hg b hb` で原像の存在を示せます。外側の復元式を出力の等号に戻すために `hg` を使います。
-/
TheoremDoc TextII.sbSurjOutside as "TextII.sbSurjOutside"

/--
`TextII.sbSurjective f g : Function.Injective g → Function.Surjective (TextII.sbMap f g)`

`TextII.sbSurjective f g hg b` は b に写る入力の存在を与えます。`g b` が内側か外側かに応じて原像を作ります。
-/
TheoremDoc TextII.sbSurjective as "TextII.sbSurjective"

/--
`TextII.schroederBernstein f g : Function.Injective f → Function.Injective g → ∃ h : α → β, Function.Bijective h`

`f : α → β` と `g : β → α` が単射なら、`rcases TextII.schroederBernstein f g hf hg with ⟨h, hh⟩` で全単射を得ます。二つの単射が互いに逆である必要はありません。
-/
TheoremDoc TextII.schroederBernstein as "TextII.schroederBernstein"

/--
`TextII.succStageZero : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ)`

`rw [TextII.succStageZero]` で最初の段階を一点集合に直します。後続写像では 0 だけが像から漏れます。
-/
TheoremDoc TextII.succStageZero as "TextII.succStageZero"

/--
`TextII.succStageStep n : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) → TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ)`

`TextII.succStageStep n ih` で帰納法の仮定から次の段階を求めます。一往復で後続写像を二度使うので値は 2 増えます。
-/
TheoremDoc TextII.succStageStep as "TextII.succStageStep"

/--
`TextII.succStageExample n : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)`

`rw [TextII.succStageExample n] at hn` で第 n 段階への所属を一点集合への所属に直せます。
-/
TheoremDoc TextII.succStageExample as "TextII.succStageExample"

/--
`TextII.succStarEven a : a ∈ TextII.sbStar Nat.succ Nat.succ ↔ ∃ n : ℕ, a = 2 * n`

`.mp` で段階の番号を取り出し、`.mpr` で偶数であることから和集合への所属を示せます。
-/
TheoremDoc TextII.succStarEven as "TextII.succStarEven"

/--
`TextII.succOddOutside n : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ`

`TextII.succOddOutside n` を `TextII.sbOutside` に渡すと、奇数での値を後続写像で戻した等式が得られます。
-/
TheoremDoc TextII.succOddOutside as "TextII.succOddOutside"

/--
`TextII.succPairSwap n : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n`

`(TextII.succPairSwap n).1` は偶数での値、`(TextII.succPairSwap n).2` は奇数での値を与えます。二度適用すると元に戻ります。
-/
TheoremDoc TextII.succPairSwap as "TextII.succPairSwap"

/--
`TextII.halfToClosedInj : Function.Injective TextII.halfToClosed`

包含写像の出力の等式 `hab` から `TextII.halfToClosedInj hab` で半開区間の入力の等式に戻れます。
-/
TheoremDoc TextII.halfToClosedInj as "TextII.halfToClosedInj"

/--
`TextII.closedHalfBounds x : 0 ≤ x.val / 2 ∧ x.val / 2 < 1`

`x : TextII.ClosedInterval` の値を半分にしたとき、`(TextII.closedHalfBounds x).1` が下端の条件、`.2` が上端の条件です。
-/
TheoremDoc TextII.closedHalfBounds as "TextII.closedHalfBounds"

/--
`TextII.closedToHalfInj : Function.Injective TextII.closedToHalf`

半分にした二つの数が一致すれば元の数も一致します。`TextII.closedToHalfInj hab` は閉区間での等式を返します。
-/
TheoremDoc TextII.closedToHalfInj as "TextII.closedToHalfInj"

/--
`TextII.intervalSameSize : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval`

`[0, 1)` と `[0, 1]` の濃度は等しいので、`rcases TextII.intervalSameSize with ⟨e⟩` によって両者を結ぶ全単射を使えます。
-/
TheoremDoc TextII.intervalSameSize as "TextII.intervalSameSize"

/--
`TextII.sizeLERefl α : TextII.SizeLE α α`

恒等写像による埋め込みです。`TextII.sizeLERefl α` は、型の有限性にかかわらず使えます。
-/
TheoremDoc TextII.sizeLERefl as "TextII.sizeLERefl"

/--
`TextII.sizeLETrans : TextII.SizeLE α β → TextII.SizeLE β γ → TextII.SizeLE α γ`

`TextII.sizeLETrans hab hbc` は、二つの埋め込みを α から γ へ向かう順に合成し、濃度の比較をつなぎます。
-/
TheoremDoc TextII.sizeLETrans as "TextII.sizeLETrans"

/--
`TextII.sizeLEAntisymm : TextII.SizeLE α β → TextII.SizeLE β α → TextII.SameSize α β`

`apply TextII.sizeLEAntisymm` で同じ濃度であることを二方向の比較に分けます。結論は全単射の存在で、型そのものの等号までは主張しません。
-/
TheoremDoc TextII.sizeLEAntisymm as "TextII.sizeLEAntisymm"

/--
`TextII.sameSizeToLE : TextII.SameSize α β → TextII.SizeLE α β ∧ TextII.SizeLE β α`

`(TextII.sameSizeToLE h).1` は全単射をそのまま、`.2` は逆写像を使った濃度の比較です。
-/
TheoremDoc TextII.sameSizeToLE as "TextII.sameSizeToLE"

/--
`TextII.sizeIffMutual : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α`

`rw [TextII.sizeIffMutual]` で濃度の一致を二方向の比較に直せます。`.mpr` は Schröder–Bernstein の定理を使う向きです。
-/
TheoremDoc TextII.sizeIffMutual as "TextII.sizeIffMutual"

/--
`TextII.finIncludeInj h : Function.Injective (TextII.finInclude h)`

`h : m ≤ n` のもとで `TextII.finIncludeInj h hab` は、`Fin n` での出力の等式から `Fin m` での入力の等式を与えます。
-/
TheoremDoc TextII.finIncludeInj as "TextII.finIncludeInj"

/--
`TextII.cardLEToSize : Fintype.card α ≤ Fintype.card β → TextII.SizeLE α β`

`[Fintype α] [Fintype β]` があるとき、`apply TextII.cardLEToSize` で単射の存在を要素数の比較に帰着できます。
-/
TheoremDoc TextII.cardLEToSize as "TextII.cardLEToSize"

/--
`TextII.sizeLEIffCardLE : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β`

`[Fintype α] [Fintype β]` のもとで `.mp` は単射の存在を個数の不等式に変えます。`.mpr` は番号を使って単射を作る向きです。
-/
TheoremDoc TextII.sizeLEIffCardLE as "TextII.sizeLEIffCardLE"

/--
`TextII.sizeLTIffCardLT : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β`

`[Fintype α] [Fintype β]` があれば、`rw [TextII.sizeLTIffCardLT]` で濃度の狭義不等式を自然数の狭義不等式に置き換えられます。
-/
TheoremDoc TextII.sizeLTIffCardLT as "TextII.sizeLTIffCardLT"

/--
`TextII.posToIntInj : Function.Injective TextII.posToInt`

正の自然数を整数として読んでも値は区別できます。`TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj` で整数への埋め込みを使えます。
-/
TheoremDoc TextII.posToIntInj as "TextII.posToIntInj"

/--
`ite_eq_left hp : (if p then t else e) = t`

`[Decidable p]` と `hp : p` があれば、`rw [ite_eq_left hp]` で通常の条件式を真の枝に書き換えます。
-/
TheoremDoc ite_eq_left as "ite_eq_left"

/--
`ite_eq_right hn : (if p then t else e) = e`

`[Decidable p]` と `hn : ¬ p` があれば、`rw [ite_eq_right hn]` で通常の条件式を偽の枝に書き換えます。
-/
TheoremDoc ite_eq_right as "ite_eq_right"

/--
`TextII.intCodePos z : 0 < TextII.intCode z`

`TextII.intCodePos z` は整数 z の符号によらず使えます。`le_of_lt` で非負性を得れば、自然数に変換しても値が保たれます。
-/
TheoremDoc TextII.intCodePos as "TextII.intCodePos"

/--
`TextII.intCodeInj : Function.Injective TextII.intCode`

符号が異なると出力の偶奇が異なります。`TextII.intCodeInj h` で符号化した値の一致を入力の一致に戻します。
-/
TheoremDoc TextII.intCodeInj as "TextII.intCodeInj"

/--
`Int.toNat_of_nonneg : 0 ≤ z → (z.toNat : ℤ) = z`

`z : ℤ` が非負のとき、`rw [Int.toNat_of_nonneg hz]` で自然数を経由した整数を元に戻します。負の整数は `Int.toNat` で 0 になります。
-/
TheoremDoc Int.toNat_of_nonneg as "Int.toNat_of_nonneg"

/--
`TextII.intCodeCast z : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z`

`rw [TextII.intCodeCast z]` で整数の符号化の値を復元できます。正の値を使うので変換による切り捨ては起こりません。
-/
TheoremDoc TextII.intCodeCast as "TextII.intCodeCast"

/--
`TextII.intCodeNatPos z : 0 < (TextII.intCode z).toNat`

`TextII.intCodeNatPos z` は自然数に直した後の正値性の証明です。`TextII.PosNat` の元を作るときの第 2 成分に使います。
-/
TheoremDoc TextII.intCodeNatPos as "TextII.intCodeNatPos"

/--
`TextII.intToPosCast z : ((TextII.intToPos z).val : ℤ) = TextII.intCode z`

正の自然数として得た出力を整数に戻した式に `rw [TextII.intToPosCast z]` を使えば、整数どうしの符号化を比較できます。
-/
TheoremDoc TextII.intToPosCast as "TextII.intToPosCast"

/--
`TextII.intToPosInj : Function.Injective TextII.intToPos`

異なる整数には異なる正の番号が付きます。`TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj` は整数から正の自然数への向きの比較です。
-/
TheoremDoc TextII.intToPosInj as "TextII.intToPosInj"

/--
`TextII.posNatSameSizeInt : TextII.SameSize TextII.PosNat ℤ`

正の自然数と整数の間に全単射があります。`TextII.sameSizeSymm TextII.posNatSameSizeInt` で向きを逆にできます。順序を保つことまでは保証されません。
-/
TheoremDoc TextII.posNatSameSizeInt as "TextII.posNatSameSizeInt"
