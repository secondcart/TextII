import Game.Topics.UncountableSets
import Mathlib.Data.Fintype.Powerset

open Set

universe cantorU

namespace TextII
set_option autoImplicit false

def cantorDiagonal {α : Type*} (f : α → Set α) : Set α :=
  {a | a ∉ f a}

theorem cantorMemDiagonal {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  rfl

theorem cantorNegOfIff (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  intro hp
  have hn : ¬ P := h.mp hp
  exact hn hp

theorem cantorNotIffNot (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro h
  have hn : ¬ P := TextII.cantorNegOfIff P h
  have hp : P := h.mpr hn
  exact hn hp

theorem cantorDiagonalNe {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  intro h
  have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a
  rw [← h] at hi
  exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi

theorem cantorMissingRange {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  intro h
  rcases h with ⟨a, ha⟩
  exact TextII.cantorDiagonalNe f a ha.symm

theorem cantorNoSurj {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩
  exact TextII.cantorDiagonalNe f d hd.symm

def cantorSingleton {α : Type*} (a : α) : Set α :=
  {a}

theorem cantorSingletonMem {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  change a ∈ ({a} : Set α)
  exact Set.mem_singleton_iff.mpr rfl

theorem cantorSingletonInj {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  intro a b h
  have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a
  rw [h] at ha
  change a ∈ ({b} : Set α) at ha
  exact Set.mem_singleton_iff.mp ha

def cantorSingletonEmbedding (α : Type*) : α ↪ Set α where
  toFun := TextII.cantorSingleton
  inj' := TextII.cantorSingletonInj

theorem cantorSizeLE (α : Type*) : TextII.SizeLE α (Set α) := by
  exact ⟨TextII.cantorSingletonEmbedding α⟩

theorem cantorNoEquiv (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective

theorem cantorStrict (α : Type*) : TextII.SizeLT α (Set α) := by
  constructor
  exact TextII.cantorSizeLE α
  exact TextII.cantorNoEquiv α

theorem cantorEmptyPowerUnique (S : Set Empty) : S = ∅ := by
  apply Set.ext
  intro x
  cases x

inductive CantorThree where
  | one
  | two
  | three
  deriving DecidableEq

def cantorThreeMap : CantorThree → Set CantorThree
  | .one => {.one, .two}
  | .two => ∅
  | .three => {.one, .three}

theorem cantorThreeDiagonal : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  apply Set.ext
  intro x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]

theorem cantorNoGreatestSize (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  exact ⟨Set α, TextII.cantorStrict α⟩

theorem cantorTwoCard : Fintype.card Bool = 2 := by
  decide

theorem cantorTwoPowerCard : Fintype.card (Set Bool) = 4 := by
  norm_num [Fintype.card_set, TextII.cantorTwoCard]

theorem cantorExerciseCard : ¬ Nonempty (Bool ≃ Set Bool) := by
  intro h
  rcases h with ⟨e⟩
  have heq := Fintype.card_congr e
  have h2 := TextII.cantorTwoCard
  have h4 := TextII.cantorTwoPowerCard
  omega

def cantorTwoMap : Bool → Set Bool
  | false => {false, true}
  | true => {false}

theorem cantorExerciseDiagonal : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  apply Set.ext
  intro x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]

theorem cantorExerciseNe : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  constructor
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap false
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap true

noncomputable def cantorDecode {α : Type*} (i : Set α → α) (x : α) : Set α := by
  classical
  exact if h : ∃ S : Set α, i S = x then Classical.choose h else ∅

theorem cantorDecodeOutside {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  classical
  unfold TextII.cantorDecode
  rw [dif_neg hx]

theorem cantorDecodeEncode {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  classical
  have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩
  unfold TextII.cantorDecode
  rw [dif_pos hex]
  apply hi
  exact Classical.choose_spec hex

theorem cantorDecodeSurj {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  intro S
  exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩

theorem cantorNoReverseInj {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  intro hi
  have hs := TextII.cantorDecodeSurj i hi
  exact TextII.cantorNoSurj (TextII.cantorDecode i) hs

theorem cantorNoReverseEmbedding (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoReverseInj e e.injective

end TextII

/-- 写像 f : α → Set α に対し、自分の像に属さない元を集めた対角集合です。 -/
DefinitionDoc TextII.cantorDiagonal as "TextII.cantorDiagonal"
/-- 元 a を a だけを含む一元集合へ送る写像です。 -/
DefinitionDoc TextII.cantorSingleton as "TextII.cantorSingleton"
/-- 一元集合への写像とその単射性をまとめた Embedding です。 -/
DefinitionDoc TextII.cantorSingletonEmbedding as "TextII.cantorSingletonEmbedding"
/-- 教科書の三元集合を表す型です。one、two、three の三つの元を持ちます。 -/
DefinitionDoc TextII.CantorThree as "TextII.CantorThree"
/-- one を one と two の集合へ、two を空集合へ、three を one と three の集合へ送ります。 -/
DefinitionDoc TextII.cantorThreeMap as "TextII.cantorThreeMap"
/-- 演習21.2(2)の写像。false を二元集合に、true を false だけの集合に送ります。 -/
DefinitionDoc TextII.cantorTwoMap as "TextII.cantorTwoMap"
/-- 部分集合の符号化 i に対し、原像があればそれを選び、なければ空集合を返す復号写像です。 -/
DefinitionDoc TextII.cantorDecode as "TextII.cantorDecode"
/-- 有限型の部分集合全体の要素数は 2 の元の要素数乗です。 -/
TheoremDoc Fintype.card_set as "Fintype.card_set"
/-- 対角集合への所属条件。 -/
TheoremDoc TextII.cantorMemDiagonal as "TextII.cantorMemDiagonal"
/-- 論理の準備：P と否定の同値から否定を得る。 -/
TheoremDoc TextII.cantorNegOfIff as "TextII.cantorNegOfIff"
/-- 命題とその否定は同値にならない。 -/
TheoremDoc TextII.cantorNotIffNot as "TextII.cantorNotIffNot"
/-- 対角集合はどの像とも異なる。 -/
TheoremDoc TextII.cantorDiagonalNe as "TextII.cantorDiagonalNe"
/-- 対角集合は写像の像に含まれない。 -/
TheoremDoc TextII.cantorMissingRange as "TextII.cantorMissingRange"
/-- 定理21.1前半：冪集合への全射は存在しない。 -/
TheoremDoc TextII.cantorNoSurj as "TextII.cantorNoSurj"
/-- 自分自身は一元集合に属する。 -/
TheoremDoc TextII.cantorSingletonMem as "TextII.cantorSingletonMem"
/-- 一元集合への写像は単射。 -/
TheoremDoc TextII.cantorSingletonInj as "TextII.cantorSingletonInj"
/-- 冪集合の濃度は元の集合以上。 -/
TheoremDoc TextII.cantorSizeLE as "TextII.cantorSizeLE"
/-- 冪集合との全単射は存在しない。 -/
TheoremDoc TextII.cantorNoEquiv as "TextII.cantorNoEquiv"
/-- 定理21.1：Cantorの定理。 -/
TheoremDoc TextII.cantorStrict as "TextII.cantorStrict"
/-- 空集合の部分集合は空集合だけ。 -/
TheoremDoc TextII.cantorEmptyPowerUnique as "TextII.cantorEmptyPowerUnique"
/-- 三元集合の例：対角集合を計算。 -/
TheoremDoc TextII.cantorThreeDiagonal as "TextII.cantorThreeDiagonal"
/-- 濃度には最大のものがない。 -/
TheoremDoc TextII.cantorNoGreatestSize as "TextII.cantorNoGreatestSize"
/-- 二元集合の要素数は2。 -/
TheoremDoc TextII.cantorTwoCard as "TextII.cantorTwoCard"
/-- 二元集合の冪集合の要素数は4。 -/
TheoremDoc TextII.cantorTwoPowerCard as "TextII.cantorTwoPowerCard"
/-- 演習21.2(1)-C：要素数による全単射の不存在。 -/
TheoremDoc TextII.cantorExerciseCard as "TextII.cantorExerciseCard"
/-- 演習21.2(2)-A：対角集合を求める。 -/
TheoremDoc TextII.cantorExerciseDiagonal as "TextII.cantorExerciseDiagonal"
/-- 演習21.2(2)-B：二つの像と異なる。 -/
TheoremDoc TextII.cantorExerciseNe as "TextII.cantorExerciseNe"
/-- 復号写像：原像がない場合。 -/
TheoremDoc TextII.cantorDecodeOutside as "TextII.cantorDecodeOutside"
/-- 単射で符号化した集合を復元できる。 -/
TheoremDoc TextII.cantorDecodeEncode as "TextII.cantorDecodeEncode"
/-- 復号写像は全射。 -/
TheoremDoc TextII.cantorDecodeSurj as "TextII.cantorDecodeSurj"
/-- 発展：冪集合から元の集合への単射は存在しない。 -/
TheoremDoc TextII.cantorNoReverseInj as "TextII.cantorNoReverseInj"
/-- 総仕上げ：逆方向のEmbeddingも存在しない。 -/
TheoremDoc TextII.cantorNoReverseEmbedding as "TextII.cantorNoReverseEmbedding"
