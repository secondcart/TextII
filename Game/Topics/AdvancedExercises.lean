import Game.Topics.BasicExercises
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

open Set

namespace TextII
set_option autoImplicit false

def productMap {α β : Type*} (p : Set α × Set β) : Set (α × β) := p.1 ×ˢ p.2

theorem productCross {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  exact ⟨h.1, h'.2⟩

def diagonalTwo : Set (Bool × Bool) := {(false, false), (true, true)}

theorem diagonalTwoMembers : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]

theorem diagonalTwoMissing : (false,true) ∉ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]

theorem productMapNotSurj : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  intro hf
  rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩
  change S ×ˢ T = TextII.diagonalTwo at h
  rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩
  rw [← h] at h00 h11
  have h01 := TextII.productCross S T false true false true h00 h11
  rw [h] at h01
  exact TextII.diagonalTwoMissing h01

theorem productMapUnitSurj (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  intro C
  refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩
  ext ⟨a, b⟩
  cases a
  simp only [TextII.productMap, Set.mem_prod, Set.mem_ofPred_eq]
  simp

theorem reviewDescendMk {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl

theorem descendInjForward {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  intro a b hab
  have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab
  have hq := hf he
  exact Quotient.exact hq

theorem descendInjBackward {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  intro x y hxy
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rcases TextII.projectionSurjective s y with ⟨b,hb⟩
  rw [← ha, ← hb] at hxy
  rw [← ha, ← hb]
  exact Quotient.sound (hf a b hxy)

theorem descendInjIff {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  constructor
  exact TextII.descendInjForward s f h
  exact TextII.descendInjBackward s f h

theorem descendSurjForward {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  intro y
  rcases hf y with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩

theorem descendSurjIff {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  constructor
  exact TextII.descendSurjForward s f h
  exact TextII.descendSurjective s f h

theorem descendRange {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Set.range (TextII.descend s f h) = Set.range f := by
  ext y
  constructor
  intro hy
  rcases hy with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩
  intro hy
  rcases hy with ⟨a,ha⟩
  exact ⟨TextII.projection s a,ha⟩

theorem reviewRangeFiber {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  exact congrArg Subtype.val h

theorem reviewQuotientRangeInj {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  intro a b h
  exact TextII.reviewRangeFiber f a b h

theorem reviewQuotientRangeSurj {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  exact TextII.toRangeSurjective f

theorem reviewQuotientRangeBijective {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.reviewQuotientRangeInj f
  exact TextII.reviewQuotientRangeSurj f

noncomputable def quotientRangeEquiv {α β : Type*} (f : α → β) : Quotient (fiberSetoid f) ≃ Set.range f := Equiv.ofBijective (quotientToRange f) (reviewQuotientRangeBijective f)

theorem quotientRangeEquivValue {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  rfl

noncomputable def listToFiniteSet {α : Type*} (l : List α) : Finset α := by
  classical
  exact l.toFinset

theorem listToFiniteSetSurj (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  classical
  intro S
  refine ⟨S.toList, ?_⟩
  exact Finset.toList_toFinset S

theorem reviewListCountable (α : Type*) [Countable α] : Countable (List α) := by
  infer_instance

theorem reviewFinsetCountable (α : Type*) [Countable α] : Countable (Finset α) := by
  letI : Countable (List α) := TextII.reviewListCountable α
  exact (TextII.listToFiniteSetSurj α).countable

abbrev FiniteSubsets (α : Type*) := {S : Set α // S.Finite}

noncomputable def finiteSubsetToFinset {α : Type*} (S : FiniteSubsets α) : Finset α := S.property.toFinset

theorem finiteSubsetRoundtrip {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  exact Set.Finite.coe_toFinset S.property

theorem finiteSubsetToFinsetInj (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  intro S T h
  apply Subtype.ext
  have he := congrArg SetLike.coe h
  rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he
  exact he

theorem finiteSubsetsCountable (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  letI : Countable (Finset α) := TextII.reviewFinsetCountable α
  exact (TextII.finiteSubsetToFinsetInj α).countable

def lineToPlane (x : ℝ) : ℝ × ℝ := (x, 0)

theorem lineToPlaneInj : Function.Injective TextII.lineToPlane := by
  intro x y h
  exact congrArg Prod.fst h

theorem reviewRatEnumeration : ∃ e : ℕ → ℚ, Function.Surjective e := by
  exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable

noncomputable def ratEnum : ℕ → ℚ := Classical.choose reviewRatEnumeration

theorem ratEnumSurj : Function.Surjective TextII.ratEnum := by
  exact Classical.choose_spec TextII.reviewRatEnumeration

noncomputable def psi (x : ℝ) : BitSeq := by
  classical
  exact fun n => if (ratEnum n : ℝ) < x then true else false

theorem ratIndexBetween {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩
  rcases TextII.ratEnumSurj q with ⟨n,hn⟩
  refine ⟨n, ?_⟩
  rw [hn]
  exact ⟨hx,hy⟩

theorem psiBitFalse (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  simp [TextII.psi, h]

theorem psiBitTrue (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  simp [TextII.psi, h]

theorem psiNeOfLt {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  intro h
  rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩
  have hb : TextII.psi x n = TextII.psi y n := congrFun h n
  have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))
  have h1 := TextII.psiBitTrue y n hy
  exact Bool.noConfusion (h0.symm.trans (hb.trans h1))

theorem psiInj : Function.Injective TextII.psi := by
  intro x y h
  rcases lt_trichotomy x y with hlt | heq | hgt
  exact False.elim (TextII.psiNeOfLt hlt h)
  exact heq
  exact False.elim (TextII.psiNeOfLt hgt h.symm)

def interleave (p : BitSeq × BitSeq) : BitSeq := fun n => if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)

theorem interleaveEven (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  have hm : (2 * n) % 2 = 0 := by omega
  have hd : (2 * n) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]

theorem interleaveOdd (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]

theorem interleaveInj : Function.Injective TextII.interleave := by
  intro p q h
  apply Prod.ext
  funext n
  have he := congrFun h (2 * n)
  rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he
  exact he
  funext n
  have he := congrFun h (2 * n + 1)
  rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he
  exact he

noncomputable def psiPair (p : ℝ × ℝ) : BitSeq × BitSeq := (psi p.1, psi p.2)

theorem psiPairInj : Function.Injective TextII.psiPair := by
  intro p q h
  apply Prod.ext
  apply TextII.psiInj
  exact congrArg Prod.fst h
  apply TextII.psiInj
  exact congrArg Prod.snd h

noncomputable def planeToLine (p : ℝ × ℝ) : ℝ := ternary (interleave (psiPair p))

theorem planeToLineInj : Function.Injective TextII.planeToLine := by
  intro p q h
  apply TextII.psiPairInj
  apply TextII.interleaveInj
  apply TextII.ternaryInj
  exact h

theorem planeLineSameSize : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  rcases TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

end TextII

/--
`TextII.productMap (S, T) = S ×ˢ T`

`(a, b) ∈ TextII.productMap (S, T)` は `a ∈ S ∧ b ∈ T` です。二つの成分を独立に選べるか調べると、直積で表せる集合を見分けられます。
-/
DefinitionDoc TextII.productMap as "TextII.productMap"

/--
`TextII.diagonalTwo = {(false, false), (true, true)}`

`Bool × Bool` のうち二つの成分が一致する点を集めます。`simp [TextII.diagonalTwo]` で具体的な点の所属を確かめられます。
-/
DefinitionDoc TextII.diagonalTwo as "TextII.diagonalTwo"

/--
`TextII.quotientRangeEquiv f = Equiv.ofBijective (TextII.quotientToRange f) (TextII.reviewQuotientRangeBijective f)`

`Quotient (TextII.fiberSetoid f) ≃ Set.range f` という対応です。逆向きには `(TextII.quotientRangeEquiv f).symm` を使えます。
-/
DefinitionDoc TextII.quotientRangeEquiv as "TextII.quotientRangeEquiv"

/--
`TextII.listToFiniteSet l = l.toFinset`

`List α` の順序と重複を忘れて `Finset α` を作ります。任意の型で重複を判定するために、ここでは古典論理で等号の判定を補っています。
-/
DefinitionDoc TextII.listToFiniteSet as "TextII.listToFiniteSet"

/--
`TextII.FiniteSubsets α = {S : Set α // S.Finite}`

`S : TextII.FiniteSubsets α` なら、`S.val` が集合で、`S.property` がその有限性の証明です。
-/
DefinitionDoc TextII.FiniteSubsets as "TextII.FiniteSubsets"

/--
`TextII.finiteSubsetToFinset S = S.property.toFinset`

`S : TextII.FiniteSubsets α` を `Finset α` に変えます。所属する元が変わらないことは `TextII.finiteSubsetRoundtrip S` で確認できます。
-/
DefinitionDoc TextII.finiteSubsetToFinset as "TextII.finiteSubsetToFinset"

/--
`TextII.lineToPlane x = (x, 0)`

実数を平面の横軸上に置きます。`(TextII.lineToPlane x).1` から元の `x` を読み取れます。
-/
DefinitionDoc TextII.lineToPlane as "TextII.lineToPlane"

/--
`TextII.ratEnum = Classical.choose TextII.reviewRatEnumeration`

`ℕ → ℚ` という全射を一つ固定します。`TextII.ratEnumSurj q` から `q` が現れる番号を取り出せます。順番や重複の有無は指定していません。
-/
DefinitionDoc TextII.ratEnum as "TextII.ratEnum"

/--
`TextII.psi x n = if (TextII.ratEnum n : ℝ) < x then true else false`

実数 `x` を有理数との比較を記録した列に変えます。比較する有理数が `x` と等しいときのビットは `false` です。
-/
DefinitionDoc TextII.psi as "TextII.psi"

/--
`TextII.interleave p n = if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)`

二本の列の組 `p` を一本にまとめます。位置 `2 * k` と `2 * k + 1` を読むと、それぞれの列の位置 `k` の値が分かります。
-/
DefinitionDoc TextII.interleave as "TextII.interleave"

/--
`TextII.psiPair p = (TextII.psi p.1, TextII.psi p.2)`

平面の点 `p` の座標を別々に二値列にします。`Prod.fst` と `Prod.snd` で各座標の比較列を取り出せます。
-/
DefinitionDoc TextII.psiPair as "TextII.psiPair"

/--
`TextII.planeToLine = TextII.ternary ∘ TextII.interleave ∘ TextII.psiPair`

二つの座標を比較列にし、交互に並べ、三進級数で一つの実数にします。`TextII.planeToLineInj` で異なる点が別々の値に移ることが分かります。
-/
DefinitionDoc TextII.planeToLine as "TextII.planeToLine"

/--
`TextII.productCross S T a a' b b' : (a, b) ∈ S ×ˢ T → (a', b') ∈ S ×ˢ T → (a, b') ∈ S ×ˢ T`

二点の所属を `h` と `h'` で与えると、`h.1` と `h'.2` を組み合わせた点の所属が得られます。
-/
TheoremDoc TextII.productCross as "TextII.productCross"

/--
`TextII.diagonalTwoMembers : (false, false) ∈ TextII.diagonalTwo ∧ (true, true) ∈ TextII.diagonalTwo`

`rcases TextII.diagonalTwoMembers with ⟨h00, h11⟩` で、対角上の二点の所属を別々の仮定にできます。
-/
TheoremDoc TextII.diagonalTwoMembers as "TextII.diagonalTwoMembers"

/--
`TextII.diagonalTwoMissing : (false, true) ∉ TextII.diagonalTwo`

`h : (false, true) ∈ TextII.diagonalTwo` が得られたら、`TextII.diagonalTwoMissing h` で矛盾します。
-/
TheoremDoc TextII.diagonalTwoMissing as "TextII.diagonalTwoMissing"

/--
`TextII.productMapNotSurj : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool))`

`TextII.diagonalTwo` が直積の形に書けないことから、全射性の仮定 `hf` を `TextII.productMapNotSurj hf` で否定できます。
-/
TheoremDoc TextII.productMapNotSurj as "TextII.productMapNotSurj"

/--
`TextII.productMapUnitSurj β : Function.Surjective (TextII.productMap (α := Unit) (β := β))`

`TextII.productMapUnitSurj β C` は `C : Set (Unit × β)` と一致する直積の存在を与えます。
-/
TheoremDoc TextII.productMapUnitSurj as "TextII.productMapUnitSurj"

/--
`TextII.reviewDescendMk s f h a : TextII.descend s f h (TextII.projection s a) = f a`

`h : ∀ a b, s.r a b → f a = f b` があれば、`rw [TextII.reviewDescendMk s f h a]` で商型上の値を代表元での値に戻せます。
-/
TheoremDoc TextII.reviewDescendMk as "TextII.reviewDescendMk"

/--
`TextII.descendInjForward s f h : Function.Injective (TextII.descend s f h) → ∀ a b, f a = f b → s.r a b`

商型上の単射性 `hi` と `hab : f a = f b` から、`TextII.descendInjForward s f h hi a b hab` で代表元の同値性を得ます。
-/
TheoremDoc TextII.descendInjForward as "TextII.descendInjForward"

/--
`TextII.descendInjBackward s f h : (∀ a b, f a = f b → s.r a b) → Function.Injective (TextII.descend s f h)`

`apply TextII.descendInjBackward s f h` で、同じ値を取る二元が同値であることを示す問題に変わります。
-/
TheoremDoc TextII.descendInjBackward as "TextII.descendInjBackward"

/--
`TextII.descendInjIff s f h : Function.Injective (TextII.descend s f h) ↔ (∀ a b, f a = f b → s.r a b)`

`h` は同値な元が同じ値を取るという条件です。`(TextII.descendInjIff s f h).mpr` を使うと、その逆を示して商型上の単射性を得られます。
-/
TheoremDoc TextII.descendInjIff as "TextII.descendInjIff"

/--
`TextII.descendSurjForward s f h : Function.Surjective (TextII.descend s f h) → Function.Surjective f`

商型上の全射性 `hs` を使って `TextII.descendSurjForward s f h hs y` とすると、`f a = y` となる代表元 `a` の存在が分かります。
-/
TheoremDoc TextII.descendSurjForward as "TextII.descendSurjForward"

/--
`TextII.descendSurjIff s f h : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f`

`.mp` は同値類から代表元へ、`.mpr` は代表元から同値類へと原像を取り替える向きです。
-/
TheoremDoc TextII.descendSurjIff as "TextII.descendSurjIff"

/--
`TextII.descendRange s f h : Set.range (TextII.descend s f h) = Set.range f`

`rw [TextII.descendRange s f h]` で、商型上の写像の像を元の写像の像に書き換えられます。
-/
TheoremDoc TextII.descendRange as "TextII.descendRange"

/--
`TextII.reviewRangeFiber f a b : TextII.toRange f a = TextII.toRange f b → (TextII.fiberSetoid f).r a b`

像の部分型で得た等号 `h` を `TextII.reviewRangeFiber f a b h` に渡せば、`f a = f b` という同値条件が得られます。
-/
TheoremDoc TextII.reviewRangeFiber as "TextII.reviewRangeFiber"

/--
`TextII.reviewQuotientRangeInj f : Function.Injective (TextII.quotientToRange f)`

商型の二元の行き先が等しいという仮定 `h` を `TextII.reviewQuotientRangeInj f h` に渡すと、二つの同値類が一致します。
-/
TheoremDoc TextII.reviewQuotientRangeInj as "TextII.reviewQuotientRangeInj"

/--
`TextII.reviewQuotientRangeSurj f : Function.Surjective (TextII.quotientToRange f)`

`y : Set.range f` に対し、`TextII.reviewQuotientRangeSurj f y` で `y` に移る同値類の存在が分かります。
-/
TheoremDoc TextII.reviewQuotientRangeSurj as "TextII.reviewQuotientRangeSurj"

/--
`TextII.reviewQuotientRangeBijective f : Function.Bijective (TextII.quotientToRange f)`

`.1` が単射性、`.2` が全射性です。`Equiv.ofBijective` に渡すと逆写像を備えた対応が得られます。
-/
TheoremDoc TextII.reviewQuotientRangeBijective as "TextII.reviewQuotientRangeBijective"

/--
`TextII.quotientRangeEquivValue f a : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a`

`a` の同値類を像に送ってから値だけを読む式を、`rw [TextII.quotientRangeEquivValue]` で簡単にできます。
-/
TheoremDoc TextII.quotientRangeEquivValue as "TextII.quotientRangeEquivValue"

/--
`TextII.listToFiniteSetSurj α : Function.Surjective (TextII.listToFiniteSet (α := α))`

`TextII.listToFiniteSetSurj α S` は有限集合 `S` を作るリストの存在を与えます。リストの順番は一意でなくても構いません。
-/
TheoremDoc TextII.listToFiniteSetSurj as "TextII.listToFiniteSetSurj"

/--
`TextII.reviewListCountable α : Countable (List α)`

`[Countable α]` のもとで使います。`letI : Countable (List α) := TextII.reviewListCountable α` として、リストを定義域とする全射に利用できます。
-/
TheoremDoc TextII.reviewListCountable as "TextII.reviewListCountable"

/--
`TextII.reviewFinsetCountable α : Countable (Finset α)`

`[Countable α]` のもとで、可算な `List α` から全射を作れば、順序や重複を忘れても可算性が保たれます。
-/
TheoremDoc TextII.reviewFinsetCountable as "TextII.reviewFinsetCountable"

/--
`TextII.finiteSubsetRoundtrip S : (TextII.finiteSubsetToFinset S : Set α) = S.val`

`S : TextII.FiniteSubsets α` の変換を取り消します。等式の仮定 `h` では `rw [TextII.finiteSubsetRoundtrip S] at h` と書けます。
-/
TheoremDoc TextII.finiteSubsetRoundtrip as "TextII.finiteSubsetRoundtrip"

/--
`TextII.finiteSubsetToFinsetInj α : Function.Injective (TextII.finiteSubsetToFinset (α := α))`

`(TextII.finiteSubsetToFinsetInj α).countable` を使えば、`Finset α` の可算性から有限部分集合全体の可算性を得られます。
-/
TheoremDoc TextII.finiteSubsetToFinsetInj as "TextII.finiteSubsetToFinsetInj"

/--
`TextII.finiteSubsetsCountable α : Countable (TextII.FiniteSubsets α)`

`[Countable α]` のもとで使います。`TextII.finiteSubsetsCountable ℕ` は自然数の有限部分集合だけを数えるときの結果です。
-/
TheoremDoc TextII.finiteSubsetsCountable as "TextII.finiteSubsetsCountable"

/--
`TextII.lineToPlaneInj : Function.Injective TextII.lineToPlane`

`h : TextII.lineToPlane x = TextII.lineToPlane y` なら `TextII.lineToPlaneInj h` で `x = y` を得ます。
-/
TheoremDoc TextII.lineToPlaneInj as "TextII.lineToPlaneInj"

/--
`TextII.reviewRatEnumeration : ∃ e : ℕ → ℚ, Function.Surjective e`

`rcases TextII.reviewRatEnumeration with ⟨e, he⟩` で、有理数をすべて含む列と全射性の証明を取り出せます。
-/
TheoremDoc TextII.reviewRatEnumeration as "TextII.reviewRatEnumeration"

/--
`TextII.ratEnumSurj : Function.Surjective TextII.ratEnum`

`rcases TextII.ratEnumSurj q with ⟨n, hn⟩` とすれば、`hn : TextII.ratEnum n = q` が得られます。
-/
TheoremDoc TextII.ratEnumSurj as "TextII.ratEnumSurj"

/--
`TextII.ratIndexBetween : x < y → ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y`

`x y : ℝ` と `hxy : x < y` に対し、`TextII.ratIndexBetween hxy` は二つの比較列を区別できる位置を与えます。
-/
TheoremDoc TextII.ratIndexBetween as "TextII.ratIndexBetween"

/--
`TextII.psiBitFalse x n : ¬ (TextII.ratEnum n : ℝ) < x → TextII.psi x n = false`

`x ≤ (TextII.ratEnum n : ℝ)` の証明 `h` があれば `TextII.psiBitFalse x n (not_lt_of_ge h)` が使えます。
-/
TheoremDoc TextII.psiBitFalse as "TextII.psiBitFalse"

/--
`TextII.psiBitTrue x n : (TextII.ratEnum n : ℝ) < x → TextII.psi x n = true`

`TextII.psiBitTrue x n h` で、厳密な不等式 `h` を位置 `n` のビットの等式に変えます。
-/
TheoremDoc TextII.psiBitTrue as "TextII.psiBitTrue"

/--
`TextII.psiNeOfLt : x < y → TextII.psi x ≠ TextII.psi y`

`x y : ℝ` で `hxy : x < y` なら、列の等号 `he` は `TextII.psiNeOfLt hxy he` として矛盾を与えます。
-/
TheoremDoc TextII.psiNeOfLt as "TextII.psiNeOfLt"

/--
`TextII.psiInj : Function.Injective TextII.psi`

`h : TextII.psi x = TextII.psi y` から `TextII.psiInj h` で `x = y` を得ます。
-/
TheoremDoc TextII.psiInj as "TextII.psiInj"

/--
`TextII.interleaveEven p n : TextII.interleave p (2 * n) = p.1 n`

`rw [TextII.interleaveEven]` で偶数位置を第一の列の成分に戻せます。位置の番号は `0` から数えます。
-/
TheoremDoc TextII.interleaveEven as "TextII.interleaveEven"

/--
`TextII.interleaveOdd p n : TextII.interleave p (2 * n + 1) = p.2 n`

`rw [TextII.interleaveOdd]` で奇数位置を第二の列の成分に戻せます。位置 `1` には第二の列の先頭が入ります。
-/
TheoremDoc TextII.interleaveOdd as "TextII.interleaveOdd"

/--
`TextII.interleaveInj : Function.Injective TextII.interleave`

`h : TextII.interleave p = TextII.interleave q` のとき `TextII.interleaveInj h` は元の列の組の等号です。
-/
TheoremDoc TextII.interleaveInj as "TextII.interleaveInj"

/--
`TextII.psiPairInj : Function.Injective TextII.psiPair`

平面の点 `p q` の等号が目標なら、`apply TextII.psiPairInj` で二組の比較列を比べられます。
-/
TheoremDoc TextII.psiPairInj as "TextII.psiPairInj"

/--
`TextII.planeToLineInj : Function.Injective TextII.planeToLine`

`TextII.lineToPlaneInj` と組み合わせて、`TextII.schroederBernstein` に両方向の単射を与えます。
-/
TheoremDoc TextII.planeToLineInj as "TextII.planeToLineInj"

/--
`TextII.planeLineSameSize : Nonempty ((ℝ × ℝ) ≃ ℝ)`

`rcases TextII.planeLineSameSize with ⟨e⟩` で平面から直線への全単射を取り出せます。`e.symm` はその逆写像です。
-/
TheoremDoc TextII.planeLineSameSize as "TextII.planeLineSameSize"

/--
`Finset.toList_toFinset S : S.toList.toFinset = S`

`S : Finset α` と `[DecidableEq α]` のもとで、リスト化してから重複を除くと元の有限集合に戻ることを示せます。
-/
TheoremDoc Finset.toList_toFinset as "Finset.toList_toFinset"

/--
`Set.Finite.coe_toFinset hS : (hS.toFinset : Set α) = S`

`hS : S.Finite` があれば、`rw [Set.Finite.coe_toFinset hS]` で有限集合を通常の集合として読む式を元に戻せます。
-/
TheoremDoc Set.Finite.coe_toFinset as "Set.Finite.coe_toFinset"

/--
`exists_rat_btwn : x < y → ∃ q : ℚ, x < (q : ℝ) ∧ (q : ℝ) < y`

実数の不等式 `hxy : x < y` に対し、`rcases exists_rat_btwn hxy with ⟨q, hx, hy⟩` で間の有理数と二つの不等式を得ます。
-/
TheoremDoc exists_rat_btwn as "exists_rat_btwn"

/--
`SetLike.coe (S : Finset α) = (S : Set α)`

有限集合をその元からなる集合として読みます。`h : S = T` なら、`congrArg SetLike.coe h` の型は `(S : Set α) = (T : Set α)` です。
-/
DefinitionDoc SetLike.coe as "SetLike.coe"
