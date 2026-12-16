import Game.Topics.CompositionQuotients
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

namespace TextII
set_option autoImplicit false

theorem natInduction {P : ℕ → Prop} (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) : ∀ n, P n :=
  Nat.rec h0 hs

theorem removeForward {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : e x.val ≠ e p := by
  intro h
  exact x.property (e.injective h)

theorem removeBackward {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : e.symm y.val ≠ p := by
  intro h
  have heq : e (e.symm y.val) = e p := congrArg (fun x : α => e x) h
  rw [e.apply_symm_apply] at heq
  exact y.property heq

def removePair {α β : Type*} (e : α ≃ β) (p : α) :
    {x : α // x ≠ p} ≃ {y : β // y ≠ e p} where
  toFun x := ⟨e x.val, removeForward e p x⟩
  invFun y := ⟨e.symm y.val, removeBackward e p y⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact e.symm_apply_apply x.val
  right_inv := by
    intro y
    apply Subtype.ext
    exact e.apply_symm_apply y.val

def smallerFinEquiv (m n : ℕ) (e : Fin (m + 1) ≃ Fin (n + 1)) : Fin m ≃ Fin n :=
  ((finSuccAboveEquiv (Fin.last m)).trans (removePair e (Fin.last m))).trans
    (finSuccAboveEquiv (e (Fin.last m))).symm

theorem finSizeZero : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  intro n e
  cases n
  rfl
  exact Fin.elim0 (e.symm 0)

theorem finSizeSuccSucc (m n : ℕ) (ih : ∀ k : ℕ, (Fin m ≃ Fin k) → m = k) (e : Fin (m + 1) ≃ Fin (n + 1)) : m + 1 = n + 1 := by
  have h : m = n := ih n (TextII.smallerFinEquiv m n e)
  exact congrArg Nat.succ h

theorem finSizeStep (m : ℕ) (ih : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n) : ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n := by
  intro n e
  cases n
  exact Fin.elim0 (e 0)
  exact TextII.finSizeSuccSucc m _ ih e

theorem finEquivSize (m : ℕ) : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  revert m
  apply TextII.natInduction
  exact TextII.finSizeZero
  exact TextII.finSizeStep

theorem numberingUnique {α : Type*} (m n : ℕ) (u : Fin m ≃ α) (v : Fin n ≃ α) : m = n := by
  exact TextII.finEquivSize m n (u.trans v.symm)

def inclusion {α : Type*} (S : Set α) : S → α := fun x => x.val

theorem inclusionInjective {α : Type*} (S : Set α) : Function.Injective (TextII.inclusion S) := by
  intro x y h
  apply Subtype.ext
  exact h

theorem subsetFinite {α : Type*} [Finite α] (S : Set α) : Finite S := by
  exact Finite.of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

theorem subsetCardLe {α : Type*} [Fintype α] (S : Set α) [Fintype S] : Fintype.card S ≤ Fintype.card α := by
  exact Fintype.card_le_of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

theorem inclusionNotSurj {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  intro hs
  apply hS
  apply Set.ext
  intro x
  constructor
  intro hx
  exact True.intro
  intro hx
  rcases hs x with ⟨y, hy⟩
  rw [← hy]
  exact y.property

theorem subsetCardLt {α : Type*} [Fintype α] (S : Set α) [Fintype S] (hS : S ≠ Set.univ) : Fintype.card S < Fintype.card α := by
  apply Fintype.card_lt_of_injective_not_surjective (TextII.inclusion S)
  exact TextII.inclusionInjective S
  exact TextII.inclusionNotSurj S hS

theorem finSubsetNumbering (n : ℕ) (T : Set (Fin n)) : ∃ m : ℕ, Nonempty (Fin m ≃ T) ∧ m ≤ n ∧ (T ≠ Set.univ → m < n) := by
  letI : Finite T := TextII.subsetFinite T
  letI : Fintype T := Fintype.ofFinite T
  refine ⟨Fintype.card T, ⟨(Fintype.equivFin T).symm⟩, ?_, ?_⟩
  have hle := TextII.subsetCardLe T
  simp only [Fintype.card_fin] at hle
  exact hle
  intro hT
  have hlt := TextII.subsetCardLt T hT
  simp only [Fintype.card_fin] at hlt
  exact hlt

theorem toRangeSurjective {α β : Type*} (f : α → β) : Function.Surjective (TextII.toRange f) := by
  intro y
  rcases y.property with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  apply Subtype.ext
  exact ha

theorem rangeFinite {α β : Type*} [Finite α] (f : α → β) : Finite (Set.range f) := by
  exact Finite.of_surjective (TextII.toRange f) (TextII.toRangeSurjective f)

theorem noEquivProper {α : Type*} [Finite α] (S : Set α) (hS : S ≠ Set.univ) : ¬ Nonempty (α ≃ S) := by
  intro h
  rcases h with ⟨e⟩
  letI : Fintype α := Fintype.ofFinite α
  letI : Finite S := TextII.subsetFinite S
  letI : Fintype S := Fintype.ofFinite S
  have hlt := TextII.subsetCardLt S hS
  have heq := Fintype.card_congr e
  omega

def positiveEvens : Set PosNat := {m | ∃ n : PosNat, m.val = 2 * n.val}

def doublePos (n : PosNat) : PosNat := ⟨2 * n.val, by have hn := n.property; omega⟩

def doubleToEvens (n : PosNat) : positiveEvens := ⟨doublePos n, ⟨n, rfl⟩⟩

theorem doubleEvensInjective : Function.Injective TextII.doubleToEvens := by
  intro a b hab
  have heq : 2 * a.val = 2 * b.val := congrArg (fun y : TextII.positiveEvens => y.val.val) hab
  apply Subtype.ext
  omega

theorem doubleEvensSurjective : Function.Surjective TextII.doubleToEvens := by
  intro y
  rcases y.property with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hn.symm

theorem doubleToEvensBijective : Function.Bijective TextII.doubleToEvens := by
  constructor
  exact TextII.doubleEvensInjective
  exact TextII.doubleEvensSurjective

def posOne : PosNat := ⟨1, by decide⟩

theorem oneNotPositiveEven : TextII.posOne ∉ TextII.positiveEvens := by
  intro h
  rcases h with ⟨n, hn⟩
  change 1 = 2 * n.val at hn
  omega

theorem evensProper : TextII.positiveEvens ≠ Set.univ := by
  intro h
  apply TextII.oneNotPositiveEven
  rw [h]
  exact Set.mem_univ TextII.posOne

theorem dedekindInfinite {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  exact Infinite.of_injective_to_set hS e.injective

theorem posNatInfinite : Infinite TextII.PosNat := by
  exact Infinite.of_injective_to_set TextII.evensProper TextII.doubleToEvensBijective.1

theorem triplePairCards {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2 := by
  constructor
  exact Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  exact Finset.card_pair_eq_two_iff.mpr hab

theorem triplePairNoEquiv {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α)) := by
  intro h
  rcases h with ⟨e⟩
  have heq := Fintype.card_congr e
  simp only [Fintype.card_coe] at heq
  have hc := TextII.triplePairCards a b c hab hac hbc
  rcases hc with ⟨h3, h2⟩
  omega

theorem toRangeInjective {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  intro a b hab
  apply hf
  exact congrArg (fun y : Set.range f => y.val) hab

theorem toRangeEquiv {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩
  exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩

theorem finiteSelfSurjective {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  apply (TextII.surjIffRangeUniv f).mpr
  by_contra hn
  exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)

theorem succInjective : Function.Injective Nat.succ := by
  intro a b hab
  omega

theorem succNotSurjective : ¬ Function.Surjective Nat.succ := by
  intro h
  rcases h 0 with ⟨a, ha⟩
  omega

end TextII

/-- 型クラスの情報を探索してゴールを証明します。 -/
TacticDoc «infer_instance»

/-- 局所的な型クラスのインスタンスを追加します。 -/
TacticDoc «letI»

/-- 有限性の証明から古典的選択で列挙データを構成する非計算的な定義です。 -/
DefinitionDoc Fintype.ofFinite as "Fintype.ofFinite"
/-- 列挙データのある型から、その要素数を持つ Fin への全単射を構成します。 -/
DefinitionDoc Fintype.equivFin as "Fintype.equivFin"
/-- 全単射から対応する一組の元を除いた部分型の間の全単射。toFun と invFun は前問の証明を利用し、逆写像条件を元の e から得ます。 -/
DefinitionDoc TextII.removePair as "TextII.removePair"
/-- Fin (n+1) の p を除いた部分型と Fin n の間の全単射。順方向は番号を飛ばし、逆方向は番号を詰めます。 -/
DefinitionDoc finSuccAboveEquiv as "finSuccAboveEquiv"
/-- 定義域の最後の番号とその行き先を除き、両側の番号を詰め直した全単射。 -/
DefinitionDoc TextII.smallerFinEquiv as "TextII.smallerFinEquiv"
/-- 部分集合 S を型として見たときの包含写像。各元の値を取り出します。 -/
DefinitionDoc TextII.inclusion as "TextII.inclusion"
/-- 正の自然数のうち、正の自然数の二倍として表せる元の集合。 -/
DefinitionDoc TextII.positiveEvens as "TextII.positiveEvens"
/-- 正の自然数を二倍する写像。 -/
DefinitionDoc TextII.doublePos as "TextII.doublePos"
/-- 正の自然数を二倍し、終域を正の偶数全体に変更した写像。 -/
DefinitionDoc TextII.doubleToEvens as "TextII.doubleToEvens"
/-- 正の自然数としての1。 -/
DefinitionDoc TextII.posOne as "TextII.posOne"
/-- 写像とその全単射性の証明から逆写像を備えた Equiv を非計算的に構成する定義。 -/
DefinitionDoc Equiv.ofBijective as "Equiv.ofBijective"

/-- 全単射 e の定義域から p を除き、終域から e p を除きます。e.injective は単射性です。 除いた元に到達しないことを確認しました。 -/
TheoremDoc TextII.removeForward as "TextII.removeForward"
/-- 逆写像 e.symm も、除いた元に到達しないことを示します。e.apply_symm_apply y は e (e.symm y) = y です。 逆方向も指定された部分型に値を取ります。 -/
TheoremDoc TextII.removeBackward as "TextII.removeBackward"
/-- Fin 0 と Fin n の全単射があれば n = 0 です。n=0 と後続の場合に分けます。 空の集合と全単射になる番号の集合も空です。 -/
TheoremDoc TextII.finSizeZero as "TextII.finSizeZero"
/-- 帰納法の仮定 ih は任意の n に対する命題です。小さい全単射を作り、ih を適用します。 n を一般化しているため、帰納法の仮定に一つ小さい番号を渡せます。 -/
TheoremDoc TextII.finSizeSuccSucc as "TextII.finSizeSuccSucc"
/-- Fin (m+1) は空ではありません。n が0なら矛盾し、後続なら前問の定理を適用します。 基底と帰納段階を組み合わせる準備ができました。 -/
TheoremDoc TextII.finSizeStep as "TextII.finSizeStep"
/-- P(m) を「任意の n について Fin m と Fin n が全単射なら m = n」とします。自然数の帰納法 は基底段階と帰納段階から P(m) を証明する自然数の帰納原理です。ゲームでは二つの段階を別のゴールとして証明します。 要素数の一意性を数学的帰納法で証明しました。card_congr は使っていません。 -/
TheoremDoc TextII.finEquivSize as "TextII.finEquivSize"
/-- u : Fin m ≃ α と v : Fin n ≃ α を合成し、Fin m ≃ Fin n を作ります。 数える方法によって要素数は変わりません。 -/
TheoremDoc TextII.numberingUnique as "TextII.numberingUnique"
/-- 有限型の間に全単射があるとき要素数が一致する既存定理。 -/
TheoremDoc Fintype.card_congr as "Fintype.card_congr"
/-- 集合 S を型として使用すると、元と所属証明を持つ部分型になります。 包含写像は元を区別します。 -/
TheoremDoc TextII.inclusionInjective as "TextII.inclusionInjective"
/-- 有限型への単射があれば定義域も有限。 -/
TheoremDoc Finite.of_injective as "Finite.of_injective"
/-- 有限型 α への単射を使って S の有限性を示します。講座と同様、この性質の帰納法ではなく既存の有限型の理論を利用します。 終域が有限であることと単射性から定義域が有限になります。 -/
TheoremDoc TextII.subsetFinite as "TextII.subsetFinite"
/-- 有限型の間の単射は定義域の要素数が終域以下であることを保証します。 -/
TheoremDoc Fintype.card_le_of_injective as "Fintype.card_le_of_injective"
/-- Fintype α と Fintype S は両方の列挙データです。 部分集合の要素数は増えません。 -/
TheoremDoc TextII.subsetCardLe as "TextII.subsetCardLe"
/-- S ≠ Set.univ は S が型全体の真部分集合であることを表します。 真部分集合では到達しない元が存在します。 -/
TheoremDoc TextII.inclusionNotSurj as "TextII.inclusionNotSurj"
/-- 有限型の間で単射かつ非全射なら、定義域の要素数は終域より真に小さい。 -/
TheoremDoc Fintype.card_lt_of_injective_not_surjective as "Fintype.card_lt_of_injective_not_surjective"
/-- 包含写像は単射かつ非全射です。 この性質の要素数の狭義不等式を得ました。 -/
TheoremDoc TextII.subsetCardLt as "TextII.subsetCardLt"
/-- 部分集合の有限性、全単射による番号付け、要素数比較をまとめます。ここは講座と同様に既存の有限型の定理を利用する形式化です。 この性質の結論を一つの命題として証明しました。 -/
TheoremDoc TextII.finSubsetNumbering as "TextII.finSubsetNumbering"
/-- 第16回の TextII.toRange を再利用します。元の写像 f 自体が全射である必要はありません。 像を終域にすると全射になります。 -/
TheoremDoc TextII.toRangeSurjective as "TextII.toRangeSurjective"
/-- 有限型からの全射があれば終域も有限。 -/
TheoremDoc Finite.of_surjective as "Finite.of_surjective"
/-- 終域 β は無限でも構いません。 有限個の入力から得られる出力は有限個です。 -/
TheoremDoc TextII.rangeFinite as "TextII.rangeFinite"
/-- 全単射があると仮定すると要素数が等しくなり、真部分集合の狭義不等式と矛盾します。 有限集合と真部分集合は同じ大きさになりません。 -/
TheoremDoc TextII.noEquivProper as "TextII.noEquivProper"
/-- 二重の部分型の値を取り出し、自然数の二倍の等号から入力の等号を示します。 二倍しても入力の区別は失われません。 -/
TheoremDoc TextII.doubleEvensInjective as "TextII.doubleEvensInjective"
/-- 正の偶数の定義から証人を選び、二重の部分型の等号を二回 Subtype.ext で展開します。 正の偶数のすべてに到達します。 -/
TheoremDoc TextII.doubleEvensSurjective as "TextII.doubleEvensSurjective"
/-- 前二問の単射性と全射性を組み合わせます。 無限集合の真部分集合との全単射を構成しました。次に真部分集合であることを証明します。 -/
TheoremDoc TextII.doubleToEvensBijective as "TextII.doubleToEvensBijective"
/-- 正の自然数1を反例にします。 真部分集合であることを示す反例を得ました。 -/
TheoremDoc TextII.oneNotPositiveEven as "TextII.oneNotPositiveEven"
/-- 1が正の自然数でありながら正の偶数でないことを使います。 正の偶数は正の自然数全体の真部分集合です。 -/
TheoremDoc TextII.evensProper as "TextII.evensProper"
/-- 自分自身の真部分集合への単射があれば型は無限。 -/
TheoremDoc Infinite.of_injective_to_set as "Infinite.of_injective_to_set"
/-- Dedekind無限とは自分自身の真部分集合と全単射が存在することです。逆方向は選択に関する問題を含むので今回は証明しません。既存の Infinite.of_injective_to_set を使用し、公理依存性の検証は別途必要です。 Dedekind無限集合は無限集合です。 -/
TheoremDoc TextII.dedekindInfinite as "TextII.dedekindInfinite"
/-- 正の偶数の真部分集合性と、二倍する写像の単射性を利用します。 有限集合にはない性質が現れました。 -/
TheoremDoc TextII.posNatInfinite as "TextII.posNatInfinite"
/-- 二元の Finset の要素数が2であることと二元が相異なることの同値。 -/
TheoremDoc Finset.card_pair_eq_two_iff as "Finset.card_pair_eq_two_iff"
/-- 第9回で利用した三元 Finset の要素数定理を再利用します。二元集合も同様に証明します。 三元集合は3個、二元集合は2個です。 -/
TheoremDoc TextII.triplePairCards as "TextII.triplePairCards"
/-- Finset をその元からなる型として見たときの Fintype.card と元の Finset.card は一致する。 -/
TheoremDoc Fintype.card_coe as "Fintype.card_coe"
/-- ↥ は Finset をその元からなる型として使用する記法です。要素数の等号を Finset.card に書き換えます。 具体的な集合でも全単射がないことを証明しました。 -/
TheoremDoc TextII.triplePairNoEquiv as "TextII.triplePairNoEquiv"
/-- 元の写像が単射なら、終域を像にしても単射性は維持されます。 像への写像の単射性が得られました。 -/
TheoremDoc TextII.toRangeInjective as "TextII.toRangeInjective"
/-- 元の写像の単射性と像への全射性を組み合わせ、Equiv.ofBijective に渡します。 この性質を適用できる形になりました。 -/
TheoremDoc TextII.toRangeEquiv as "TextII.toRangeEquiv"
/-- 方針に従い、像が真部分集合だと仮定してこの性質に矛盾させます。有限型一般で証明します。 既存の Finite.surjective_of_injective に頼らず、この性質を用いて証明しました。 -/
TheoremDoc TextII.finiteSelfSurjective as "TextII.finiteSelfSurjective"
/-- 無限集合で有限集合の性質が失敗する例を扱います。Nat.succ n は n+1 です。 自然数の後続写像は単射です。 -/
TheoremDoc TextII.succInjective as "TextII.succInjective"
/-- 自然数全体では単射だからといって全射であるとは限りません。0に到達できないことを示します。 有限性という仮定の重要性が分かりました。 -/
TheoremDoc TextII.succNotSurjective as "TextII.succNotSurjective"

/-- 基底 P 0 と、任意の n についての P n → P (n+1) から、すべての n について P n を得ます。`revert n` で n をゴールに戻した後、`apply TextII.natInduction` と入力すると二つのゴールに分かれます。 -/
TheoremDoc TextII.natInduction as "TextII.natInduction"

/-- `revert n` は局所変数 n を、ゴールの全称量化に戻します。n に依存する仮定も一緒に戻ります。 -/
TacticDoc «revert»
