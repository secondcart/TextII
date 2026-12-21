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
  have heq : e (e.symm y.val) = e p := congrArg e h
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
  ext x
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
  have hpos := congrArg Subtype.val hab
  have heq : 2 * a.val = 2 * b.val := congrArg Subtype.val hpos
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

theorem existsNonEven : ∃ x : TextII.PosNat, x ∉ TextII.positiveEvens := by
  refine ⟨⟨1, by decide⟩, ?_⟩
  intro h
  rcases h with ⟨n, hn⟩
  change 1 = 2 * n.val at hn
  omega

theorem evensProper : TextII.positiveEvens ≠ Set.univ := by
  intro h
  rcases TextII.existsNonEven with ⟨x, hx⟩
  apply hx
  rw [h]
  exact Set.mem_univ x

theorem dedekindInfinite {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  exact Infinite.of_injective_to_set hS e.injective

theorem posNatInfinite : Infinite TextII.PosNat := by
  apply TextII.dedekindInfinite TextII.positiveEvens
  exact TextII.evensProper
  exact Equiv.ofBijective TextII.doubleToEvens TextII.doubleToEvensBijective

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
  exact congrArg Subtype.val hab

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

/--
`Fintype.ofFinite α : Fintype α`

`[Finite α]` から古典的選択で列挙データを取り出します。`letI : Fintype α := Fintype.ofFinite α` と置くと、その証明の中で `Fintype.card α` が使えます。
-/
DefinitionDoc Fintype.ofFinite as "Fintype.ofFinite"
/--
`Fintype.equivFin α : α ≃ Fin (Fintype.card α)`

`[Fintype α]` のもとで重複も欠番もない番号付けを一つ選びます。番号から元に戻る向きには `(Fintype.equivFin α).symm` を使います。
-/
DefinitionDoc Fintype.equivFin as "Fintype.equivFin"
/--
`TextII.removePair e p : {x : α // x ≠ p} ≃ {y : β // y ≠ e p}`

`e : α ≃ β` から、対応する組 `p` と `e p` を除いた全単射です。`TextII.removePair e p x` の値は `e x.val` で、逆向きは `(TextII.removePair e p).symm` です。
-/
DefinitionDoc TextII.removePair as "TextII.removePair"
/--
`finSuccAboveEquiv p : Fin n ≃ {x : Fin (n + 1) // x ≠ p}`

`p : Fin (n + 1)` を飛ばして番号を振ります。例えば p が 1 なら 0 は 0 に、1 以上の番号は一つ大きい番号に写ります。`(finSuccAboveEquiv p).symm` で隙間を詰めます。
-/
DefinitionDoc finSuccAboveEquiv as "finSuccAboveEquiv"
/--
`TextII.smallerFinEquiv m n : (Fin (m + 1) ≃ Fin (n + 1)) → (Fin m ≃ Fin n)`

`TextII.smallerFinEquiv m n e` は `Fin.last m` とその行き先を除き、残りに番号を振り直します。`Fin m` についての帰納法の仮定に渡せます。
-/
DefinitionDoc TextII.smallerFinEquiv as "TextII.smallerFinEquiv"
/--
`TextII.inclusion S x = x.val`

`S : Set α` に対して `TextII.inclusion S : S → α` は所属証明を外して値を返します。`x.property` からその値が S に属すると分かります。
-/
DefinitionDoc TextII.inclusion as "TextII.inclusion"
/--
`TextII.positiveEvens = {m : TextII.PosNat | ∃ n : TextII.PosNat, m.val = 2 * n.val}`

正の偶数全体です。`h : m ∈ TextII.positiveEvens` なら `rcases h with ⟨n, hn⟩` で半分の数と等式を取り出せます。
-/
DefinitionDoc TextII.positiveEvens as "TextII.positiveEvens"
/--
`(TextII.doublePos n).val = 2 * n.val`

`TextII.doublePos : TextII.PosNat → TextII.PosNat` は 2 倍した値とその正値性を返します。値だけを比べるときはこの等式を `rfl` で示せます。
-/
DefinitionDoc TextII.doublePos as "TextII.doublePos"
/--
`(TextII.doubleToEvens n).val.val = 2 * n.val`

`TextII.doubleToEvens : TextII.PosNat → TextII.positiveEvens` は終域を正の偶数に絞った写像です。画面の `↑↑y` は `y.val.val` です。正の偶数から正の自然数を経て自然数に戻ります。
-/
DefinitionDoc TextII.doubleToEvens as "TextII.doubleToEvens"
/--
`TextII.posOne.val = 1`

`TextII.posOne : TextII.PosNat` は自然数 1 と `0 < 1` の証明の組です。正の自然数に関する全称命題を、最小の元で確かめるときに渡せます。
-/
DefinitionDoc TextII.posOne as "TextII.posOne"
/--
`Equiv.ofBijective f : Function.Bijective f → (α ≃ β)`

`f : α → β` と全単射性の証明 `hf` から、逆写像も備えた `Equiv.ofBijective f hf` を作ります。逆向きは `(Equiv.ofBijective f hf).symm` です。逆像の元を選ぶ実装は古典的選択を使います。
-/
DefinitionDoc Equiv.ofBijective as "Equiv.ofBijective"
/--
`TextII.removeForward e p x : e x.val ≠ e p`

`e : α ≃ β`、`x : {x : α // x ≠ p}` とします。もし `h : e x.val = e p` なら `e.injective h` が `x.property` と矛盾します。出力に添える証明として使えます。
-/
TheoremDoc TextII.removeForward as "TextII.removeForward"
/--
`TextII.removeBackward e p y : e.symm y.val ≠ p`

`y : {y : β // y ≠ e p}` を逆向きに送っても p に戻りません。戻ると仮定した等式に `congrArg e` を使うと、`e.apply_symm_apply` で y の値を復元できます。
-/
TheoremDoc TextII.removeBackward as "TextII.removeBackward"
/--
`TextII.finSizeZero : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n`

`TextII.finSizeZero n e` は空の型と全単射を持つ番号の個数を決めます。n が正なら逆写像で空の型に元ができるためです。
-/
TheoremDoc TextII.finSizeZero as "TextII.finSizeZero"
/--
`TextII.finSizeSuccSucc m n : (∀ k : ℕ, (Fin m ≃ Fin k) → m = k) → (Fin (m + 1) ≃ Fin (n + 1)) → m + 1 = n + 1`

両方の個数が正の場合です。`TextII.finSizeSuccSucc m n ih e` は一組を除いた対応に `ih` を適用し、得た等式の両辺に 1 を足します。
-/
TheoremDoc TextII.finSizeSuccSucc as "TextII.finSizeSuccSucc"
/--
`TextII.finSizeStep m : (∀ k : ℕ, (Fin m ≃ Fin k) → m = k) → ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n`

`TextII.finSizeStep m ih` は帰納段階全体です。相手が空の場合の矛盾と、相手が空でない場合の `TextII.finSizeSuccSucc` をまとめて扱えます。
-/
TheoremDoc TextII.finSizeStep as "TextII.finSizeStep"
/--
`TextII.finEquivSize m : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n`

`e : Fin m ≃ Fin n` から `TextII.finEquivSize m n e` で個数の等式が得られます。異なる個数の間の全単射を仮定したときは、この等式が矛盾を与えます。
-/
TheoremDoc TextII.finEquivSize as "TextII.finEquivSize"
/--
`TextII.numberingUnique m n : (Fin m ≃ α) → (Fin n ≃ α) → m = n`

同じ型に二つの方法で番号を振ったとき、`TextII.numberingUnique m n u v` で番号の個数を比較できます。個々の元についた番号は違っていても構いません。
-/
TheoremDoc TextII.numberingUnique as "TextII.numberingUnique"
/--
`Fintype.card_congr e : Fintype.card α = Fintype.card β`

`[Fintype α]` と `[Fintype β]` のもとで、`e : α ≃ β` から要素数の等式を得ます。`have heq := Fintype.card_congr e` として個数の計算に使えます。
-/
TheoremDoc Fintype.card_congr as "Fintype.card_congr"
/--
`TextII.inclusionInjective S : Function.Injective (TextII.inclusion S)`

`h : TextII.inclusion S x = TextII.inclusion S y` に `TextII.inclusionInjective S h` を使うと `x = y` になります。所属証明を比較する必要はありません。
-/
TheoremDoc TextII.inclusionInjective as "TextII.inclusionInjective"
/--
`Finite.of_injective f : Function.Injective f → Finite α`

`f : α → β` と `[Finite β]` のもとで、`Finite.of_injective f hf` は単射性 `hf` から定義域の有限性を導きます。部分集合には包含写像を使えます。
-/
TheoremDoc Finite.of_injective as "Finite.of_injective"
/--
`TextII.subsetFinite S : Finite S`

`[Finite α]` のもとで `S : Set α` を型と見たときも有限です。`letI : Finite S := TextII.subsetFinite S` として部分集合についての定理に渡せます。
-/
TheoremDoc TextII.subsetFinite as "TextII.subsetFinite"
/--
`Fintype.card_le_of_injective f : Function.Injective f → Fintype.card α ≤ Fintype.card β`

`f : α → β` の両側に列挙データがあれば、`Fintype.card_le_of_injective f hf` で単射の向きに合わせて要素数を比較できます。
-/
TheoremDoc Fintype.card_le_of_injective as "Fintype.card_le_of_injective"
/--
`TextII.subsetCardLe S : Fintype.card S ≤ Fintype.card α`

`S : Set α` と `[Fintype α]`、`[Fintype S]` が必要です。`α = Fin n` の場合は `Fintype.card_fin` で右辺を n に直せます。
-/
TheoremDoc TextII.subsetCardLe as "TextII.subsetCardLe"
/--
`TextII.inclusionNotSurj S : S ≠ Set.univ → ¬ Function.Surjective (TextII.inclusion S)`

`hS : S ≠ Set.univ` なら、包含写像が全射だという仮定 `hs` に `TextII.inclusionNotSurj S hS hs` を使って矛盾を得ます。有限性は不要です。
-/
TheoremDoc TextII.inclusionNotSurj as "TextII.inclusionNotSurj"
/--
`Fintype.card_lt_of_injective_not_surjective f : Function.Injective f → ¬ Function.Surjective f → Fintype.card α < Fintype.card β`

`f : α → β` の両側に列挙データがあるとき、`apply Fintype.card_lt_of_injective_not_surjective f` で、単射であることと全射でないことの二つが目標になります。
-/
TheoremDoc Fintype.card_lt_of_injective_not_surjective as "Fintype.card_lt_of_injective_not_surjective"
/--
`TextII.subsetCardLt S : S ≠ Set.univ → Fintype.card S < Fintype.card α`

`S : Set α`、`[Fintype α]`、`[Fintype S]` のもとで `TextII.subsetCardLt S hS` を使います。真部分集合であるという仮定 `hS` があるので厳密な不等号になります。
-/
TheoremDoc TextII.subsetCardLt as "TextII.subsetCardLt"
/--
`TextII.finSubsetNumbering n T : ∃ m : ℕ, Nonempty (Fin m ≃ T) ∧ m ≤ n ∧ (T ≠ Set.univ → m < n)`

`T : Set (Fin n)` を数え直せます。`rcases TextII.finSubsetNumbering n T with ⟨m, he, hle, hlt⟩` で個数・番号付けの存在・二種類の比較を取り出します。
-/
TheoremDoc TextII.finSubsetNumbering as "TextII.finSubsetNumbering"
/--
`TextII.toRangeSurjective f : Function.Surjective (TextII.toRange f)`

`y : Set.range f` に対し、`TextII.toRangeSurjective f y` から y に写る入力を取り出せます。終域を像に限る前の f は全射でなくても構いません。
-/
TheoremDoc TextII.toRangeSurjective as "TextII.toRangeSurjective"
/--
`Finite.of_surjective f : Function.Surjective f → Finite β`

`f : α → β` と `[Finite α]` があるとき、`Finite.of_surjective f hf` で全射性 `hf` から終域の有限性を得ます。出力が重なっても使えます。
-/
TheoremDoc Finite.of_surjective as "Finite.of_surjective"
/--
`TextII.rangeFinite f : Finite (Set.range f)`

`f : α → β` で `[Finite α]` があれば、`letI : Finite (Set.range f) := TextII.rangeFinite f` として像の有限性を使えます。β 全体の有限性は仮定しません。
-/
TheoremDoc TextII.rangeFinite as "TextII.rangeFinite"
/--
`TextII.noEquivProper S : S ≠ Set.univ → ¬ Nonempty (α ≃ S)`

`[Finite α]` のもと、`S : Set α` が真部分集合である証明 `hS` と全単射の存在 `he` を `TextII.noEquivProper S hS he` に渡すと矛盾します。
-/
TheoremDoc TextII.noEquivProper as "TextII.noEquivProper"
/--
`TextII.doubleEvensInjective : Function.Injective TextII.doubleToEvens`

`h : TextII.doubleToEvens a = TextII.doubleToEvens b` に対して `TextII.doubleEvensInjective h` は `a = b` を返します。自然数の 2 倍を取り消せるためです。
-/
TheoremDoc TextII.doubleEvensInjective as "TextII.doubleEvensInjective"
/--
`TextII.doubleEvensSurjective : Function.Surjective TextII.doubleToEvens`

`y : TextII.positiveEvens` に `TextII.doubleEvensSurjective y` を使うと、2 倍して y になる正の自然数が得られます。`y.property` がその存在を保証します。
-/
TheoremDoc TextII.doubleEvensSurjective as "TextII.doubleEvensSurjective"
/--
`TextII.doubleToEvensBijective : Function.Bijective TextII.doubleToEvens`

`TextII.doubleToEvensBijective.1` は単射性、`TextII.doubleToEvensBijective.2` は全射性です。両方まとめて `Equiv.ofBijective` に渡すと正の自然数と正の偶数の対応を作れます。
-/
TheoremDoc TextII.doubleToEvensBijective as "TextII.doubleToEvensBijective"
/--
`TextII.existsNonEven : ∃ x : TextII.PosNat, x ∉ TextII.positiveEvens`

`rcases TextII.existsNonEven with ⟨x, hx⟩` で正の偶数から漏れる元を取り出せます。`hx` を使えば、全体集合との等号を否定できます。
-/
TheoremDoc TextII.existsNonEven as "TextII.existsNonEven"
/--
`TextII.evensProper : TextII.positiveEvens ≠ Set.univ`

正の偶数全体は正の自然数全体の真部分集合です。`TextII.dedekindInfinite TextII.positiveEvens TextII.evensProper` の残りの引数は、この二つの型の間の全単射です。
-/
TheoremDoc TextII.evensProper as "TextII.evensProper"
/--
`Infinite.of_injective_to_set : S ≠ Set.univ → ∀ {f : α → S}, Function.Injective f → Infinite α`

`S : Set α` が真部分集合である証明 `hS` と、`f : α → S` の単射性 `hf` を `Infinite.of_injective_to_set hS hf` に渡します。f が全射かどうかは問いません。
-/
TheoremDoc Infinite.of_injective_to_set as "Infinite.of_injective_to_set"
/--
`TextII.dedekindInfinite S : S ≠ Set.univ → (α ≃ S) → Infinite α`

`S : Set α` が真部分集合である証明 `hS` と全単射 `e : α ≃ S` があれば、`TextII.dedekindInfinite S hS e` で α の無限性を示せます。
-/
TheoremDoc TextII.dedekindInfinite as "TextII.dedekindInfinite"
/--
`TextII.posNatInfinite : Infinite TextII.PosNat`

正の自然数全体は無限です。`letI : Infinite TextII.PosNat := TextII.posNatInfinite` と置くと、無限性を仮定する定理にこの型を使えます。
-/
TheoremDoc TextII.posNatInfinite as "TextII.posNatInfinite"
/--
`Finset.card_pair_eq_two_iff : ({a, b} : Finset α).card = 2 ↔ a ≠ b`

`[DecidableEq α]` のもとで `Finset.card_pair_eq_two_iff.mpr hab` は `hab : a ≠ b` から要素数を求めます。`.mp` で個数から相異なることも分かります。
-/
TheoremDoc Finset.card_pair_eq_two_iff as "Finset.card_pair_eq_two_iff"
/--
`TextII.triplePairCards a b c : a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2`

`[DecidableEq α]` のもとで `rcases TextII.triplePairCards a b c hab hac hbc with ⟨h3, h2⟩` とすると、二つの集合の個数を別々の等式として使えます。
-/
TheoremDoc TextII.triplePairCards as "TextII.triplePairCards"
/--
`Fintype.card_coe S : Fintype.card ↥S = S.card`

`S : Finset α` を型として数えた個数と有限集合として数えた個数を結びます。`simp only [Fintype.card_coe] at heq` で全単射から得た等式を有限集合の式に直せます。
-/
TheoremDoc Fintype.card_coe as "Fintype.card_coe"
/--
`TextII.triplePairNoEquiv a b c : a ≠ b → a ≠ c → b ≠ c → ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α))`

`[DecidableEq α]` のもとで `TextII.triplePairNoEquiv a b c hab hac hbc` に全単射の存在を渡すと矛盾します。`↥` は有限集合をその元からなる型として読む記号です。
-/
TheoremDoc TextII.triplePairNoEquiv as "TextII.triplePairNoEquiv"
/--
`TextII.toRangeInjective f : Function.Injective f → Function.Injective (TextII.toRange f)`

`hf : Function.Injective f` があれば、終域を像に限った写像の出力の等式 `h` から `TextII.toRangeInjective f hf h` で入力の等式を得ます。
-/
TheoremDoc TextII.toRangeInjective as "TextII.toRangeInjective"
/--
`TextII.toRangeEquiv f : Function.Injective f → Nonempty (α ≃ Set.range f)`

`f : α → β` が単射なら `TextII.toRangeEquiv f hf` で定義域と像の間の全単射の存在が分かります。対応そのものが必要なら `rcases` で取り出します。
-/
TheoremDoc TextII.toRangeEquiv as "TextII.toRangeEquiv"
/--
`TextII.finiteSelfSurjective f : Function.Injective f → Function.Surjective f`

`[Finite α]` と `f : α → α` が必要です。単射性 `hf` と任意の出力 y に対して `TextII.finiteSelfSurjective f hf y` から原像が得られます。
-/
TheoremDoc TextII.finiteSelfSurjective as "TextII.finiteSelfSurjective"
/--
`TextII.succInjective : Function.Injective Nat.succ`

`h : Nat.succ a = Nat.succ b` から `TextII.succInjective h` で `a = b` が得られます。後続写像では異なる入力が同じ出力になることはありません。
-/
TheoremDoc TextII.succInjective as "TextII.succInjective"
/--
`TextII.succNotSurjective : ¬ Function.Surjective Nat.succ`

`hs : Function.Surjective Nat.succ` と仮定すれば `TextII.succNotSurjective hs` が矛盾を与えます。自然数の後続写像の像は正の自然数全体です。
-/
TheoremDoc TextII.succNotSurjective as "TextII.succNotSurjective"
/--
`TextII.natInduction : P 0 → (∀ n : ℕ, P n → P (n + 1)) → ∀ n : ℕ, P n`

`P : ℕ → Prop` とします。`revert m` で m をゴールに戻して `apply TextII.natInduction` とすると、基底と帰納段階に分かれます。ほかの変数についての全称量化も P の中に残せます。
-/
TheoremDoc TextII.natInduction as "TextII.natInduction"

/-- `infer_instance` は登録済みの型クラスの情報から目標の証明を探します。例えば `Finite (Fin n)` には任意の n で使える証明があります。 -/
TacticDoc «infer_instance»

/-- `letI : Fintype α := Fintype.ofFinite α` は、列挙データをこの証明の中で使えるようにします。以後の `Fintype.card α` が参照するのはこのデータです。 -/
TacticDoc «letI»

/-- `revert m` は局所変数 m をゴールの全称量化に戻します。m に依存する仮定があれば一緒に戻るので、どこまでを帰納法の仮定に含めたいか確認しましょう。 -/
TacticDoc «revert»
