import Game.Topics.OrderRelations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

namespace TextII
set_option autoImplicit false

noncomputable def squareMap (x : ℝ) : ℝ := x ^ 2

def graphOf {α β : Type*} (f : α → β) : Set (α × β) :=
  {p | f p.1 = p.2}

def alternating (n : ℕ) : Fin 2 := if n % 2 = 0 then 0 else 1

def triple : Fin 3 → ℕ := fun i => i.val + 10

abbrev NonnegReal := {x : ℝ // 0 ≤ x}

noncomputable def squareToNonneg (x : ℝ) : NonnegReal := ⟨x ^ 2, sq_nonneg x⟩

def restrictTo {α β : Type*} (f : α → β) (S : Set α) : {x : α // x ∈ S} → β :=
  fun x => f x.val

noncomputable def addOne (x : ℝ) : ℝ := x + 1

noncomputable def shiftedSquare (x : ℝ) : ℝ := x ^ 2 - 1

noncomputable def shiftedRestricted (x : NonnegReal) : ℝ := shiftedSquare x.val

noncomputable def doubleMap (x : ℝ) : ℝ := 2 * x

theorem graphUnique {α β : Type*} (f : α → β) (a : α) : ∃! b : β, (a, b) ∈ TextII.graphOf f := by
  refine ⟨f a, ?_, ?_⟩
  rfl
  intro b hb
  exact hb.symm

theorem finiteMapCard (m n : ℕ) : Fintype.card (Fin m → Fin n) = n ^ m := by
  simp only [Fintype.card_fun, Fintype.card_fin]

theorem squareRange : Set.range TextII.squareMap = Set.Ici (0 : ℝ) := by
  ext y
  change (∃ x : ℝ, x ^ 2 = y) ↔ 0 ≤ y
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
  rw [hx] at hnonneg
  exact hnonneg
  intro hy
  refine ⟨Real.sqrt y, ?_⟩
  exact Real.sq_sqrt hy

theorem rangeRestrict {α β : Type*} (f : α → β) (S : Set α) : Set.range (TextII.restrictTo f S) = Set.image f S := by
  ext y
  constructor
  intro h
  rcases h with ⟨x, hx⟩
  exact ⟨x.val, x.property, hx⟩
  intro h
  rcases h with ⟨x, hxS, hx⟩
  exact ⟨⟨x, hxS⟩, hx⟩

theorem mapCompAssoc {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  funext x
  rfl

theorem mapIdComp {α β : Type*} (f : α → β) : id ∘ f = f := by
  funext x
  rfl

theorem mapCompId {α β : Type*} (f : α → β) : f ∘ id = f := by
  funext x
  rfl

theorem shiftedRange : Set.range TextII.shiftedSquare = Set.Ici (-1 : ℝ) := by
  ext y
  change (∃ x : ℝ, x ^ 2 - 1 = y) ↔ -1 ≤ y
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  linarith
  intro hy
  have hnonneg : 0 ≤ y + 1 := by linarith
  refine ⟨Real.sqrt (y + 1), ?_⟩
  rw [Real.sq_sqrt hnonneg]
  ring

theorem shiftedRestrictedRange : Set.range TextII.shiftedRestricted = Set.Ici (-1 : ℝ) := by
  ext y
  simp only [Set.mem_range, Set.mem_Ici, TextII.shiftedRestricted, TextII.shiftedSquare]
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val
  linarith
  intro hy
  have hnonneg : 0 ≤ y + 1 := by linarith
  refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩
  rw [Real.sq_sqrt hnonneg]
  ring

theorem shiftedCollision : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  refine ⟨1, -1, ?_, ?_⟩
  norm_num
  unfold TextII.shiftedSquare
  norm_num

theorem restrictedNoCollision (a b : TextII.NonnegReal) (h : TextII.shiftedRestricted a = TextII.shiftedRestricted b) : a = b := by
  change a.val ^ 2 - 1 = b.val ^ 2 - 1 at h
  have hs : a.val ^ 2 = b.val ^ 2 := by linarith
  have hroot := congrArg Real.sqrt hs
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hroot
  apply Subtype.ext
  exact hroot

theorem addAfterDouble : TextII.addOne ∘ TextII.doubleMap = (fun x : ℝ => 2 * x + 1) := by
  funext x
  rfl

theorem doubleAfterAdd : TextII.doubleMap ∘ TextII.addOne = (fun x : ℝ => 2 * x + 2) := by
  funext x
  change 2 * (x + 1) = 2 * x + 2
  ring

theorem differentCompositions : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  intro h
  have hv := congrFun h 0
  simp only [Function.comp_apply, TextII.addOne, TextII.doubleMap] at hv
  norm_num at hv

end TextII

/--
`funext x` は写像の等号 `f = g` を、任意の入力 x での等号 `f x = g x` に変えます。例えば `id ∘ f = f` なら、次は `(id ∘ f) x = f x` を示します。

集合の等号 `S = T` に `ext x` を使うと、目標は `x ∈ S ↔ x ∈ T` です。写像では出力の等しさ、集合では所属の同値を比べます。
-/
TacticDoc funext
/--
`TextII.squareMap x = x ^ 2`

実数を二乗する写像です。`unfold TextII.squareMap` で入力を二乗した式に戻し、正負の入力の値を比べられます。
-/
DefinitionDoc TextII.squareMap as "TextII.squareMap"
/--
`TextII.graphOf f = {p | f p.1 = p.2}`

第10回で扱う二項関係と同様に、順序対の集合で対応を表します。`(a, b) ∈ TextII.graphOf f` は `f a = b` と読めます。入力と出力の型は異なってもかまいません。
-/
DefinitionDoc TextII.graphOf as "TextII.graphOf"
/--
`Fintype.card α : ℕ`

有限型 `α` の元の個数です。`Fintype.card (α → β)` なら、定義域と終域を固定したときの写像の総数を数えます。
-/
DefinitionDoc Fintype.card as "Fintype.card"
/--
`Fintype.card_fin n : Fintype.card (Fin n) = n`

`Fin n` の元は n 未満の自然数です。`rw [Fintype.card_fin]` で個数を n に書き換えます。
-/
TheoremDoc Fintype.card_fin as "Fintype.card_fin"
/--
`TextII.graphUnique f a : ∃! b, (a, b) ∈ TextII.graphOf f`

入力 a を固定すると、グラフ上で対になる出力はただ一つです。`rcases TextII.graphUnique f a with ⟨b, hb, hu⟩` で出力、所属の証明、一意性を取り出せます。
-/
TheoremDoc TextII.graphUnique as "TextII.graphUnique"
/--
`Fintype.card_fun : Fintype.card (α → β) = Fintype.card β ^ Fintype.card α`

各入力に対し、終域のどの元も選べます。有限型の写像の個数を `rw [Fintype.card_fun]` で書き換えると、入力の個数が指数になります。
-/
TheoremDoc Fintype.card_fun as "Fintype.card_fun"
/--
`TextII.finiteMapCard m n : Fintype.card (Fin m → Fin n) = n ^ m`

入力 m 個に対し、それぞれ n 通りの選択があります。`rw [TextII.finiteMapCard]` で写像の個数を自然数のべき乗に直します。
-/
TheoremDoc TextII.finiteMapCard as "TextII.finiteMapCard"
/--
`TextII.alternating n = if n % 2 = 0 then 0 else 1`

偶数番目に 0、奇数番目に 1 を返す列 `ℕ → Fin 2` です。`TextII.alternating 0` が初項です。
-/
DefinitionDoc TextII.alternating as "TextII.alternating"
/--
`TextII.triple i = i.val + 10`

添字が `Fin 3` の有限列です。`TextII.triple 1` は添字を自然数として取り出して 10 を足した値で、列の第2項です。
-/
DefinitionDoc TextII.triple as "TextII.triple"
/--
`Set.range f = {y | ∃ x, f x = y}`

定義域全体から得られる出力の集合です。`hy : y ∈ Set.range f` に対して `rcases hy with ⟨x, hx⟩` で入力 x と `hx : f x = y` が得られます。
-/
DefinitionDoc Set.range as "Set.range"
/--
`Real.sq_sqrt : 0 ≤ a → (Real.sqrt a) ^ 2 = a`

非負の実数の平方根を二乗すると元に戻ります。`ha : 0 ≤ a` があれば `rw [Real.sq_sqrt ha]` で二乗を消せます。
-/
TheoremDoc Real.sq_sqrt as "Real.sq_sqrt"
/--
`TextII.NonnegReal = {x : ℝ // 0 ≤ x}`

非負の実数からなる部分型です。`x : TextII.NonnegReal` の値は `x.val`、その非負性の証明は `x.property : 0 ≤ x.val` です。
-/
DefinitionDoc TextII.NonnegReal as "TextII.NonnegReal"
/--
`TextII.squareToNonneg x = ⟨x ^ 2, sq_nonneg x⟩`

終域は `TextII.NonnegReal` です。`(TextII.squareToNonneg x).val` で二乗の値を、`(TextII.squareToNonneg x).property` で非負性を取り出せます。
-/
DefinitionDoc TextII.squareToNonneg as "TextII.squareToNonneg"
/--
`TextII.squareRange : Set.range TextII.squareMap = Set.Ici (0 : ℝ)`

平方写像の像は非負の実数全体です。`rw [TextII.squareRange]` で像を区間に直すと、所属は `0 ≤ y` になります。
-/
TheoremDoc TextII.squareRange as "TextII.squareRange"
/--
`Real.sqrt_sq_eq_abs x : Real.sqrt (x ^ 2) = |x|`

実数を二乗して平方根を取ると絶対値が得られます。入力の符号は問いません。逆向きには `(Real.sqrt_sq_eq_abs x).symm` を使います。
-/
TheoremDoc Real.sqrt_sq_eq_abs as "Real.sqrt_sq_eq_abs"
/--
`TextII.restrictTo f S x = f x.val`

定義域を `{x // x ∈ S}` に制限し、終域は保ちます。`x.property` を使うと、元の入力が S に属することを示せます。
-/
DefinitionDoc TextII.restrictTo as "TextII.restrictTo"
/--
`Set.image f S = {y | ∃ x ∈ S, f x = y}`

部分集合 S の像は `f '' S` とも書きます。`hx : x ∈ S` と `he : f x = y` から `exact ⟨x, hx, he⟩` で所属を示せます。
-/
DefinitionDoc Set.image as "Set.image"
/--
`TextII.rangeRestrict f S : Set.range (TextII.restrictTo f S) = Set.image f S`

定義域を S に制限した写像の値域が、元の写像による S の像です。`rw [TextII.rangeRestrict]` で部分型の入力を S への所属条件に移せます。
-/
TheoremDoc TextII.rangeRestrict as "TextII.rangeRestrict"
/--
`TextII.addOne x = x + 1`

実数に 1 を足します。`(g ∘ TextII.addOne) x` では、足した結果を g の入力にします。
-/
DefinitionDoc TextII.addOne as "TextII.addOne"
/--
`TextII.mapCompAssoc f g h : h ∘ (g ∘ f) = (h ∘ g) ∘ f`

`rw [TextII.mapCompAssoc]` で括弧を付け替えます。どちらも `h (g (f x))` を返し、作用する順番は同じです。
-/
TheoremDoc TextII.mapCompAssoc as "TextII.mapCompAssoc"
/--
`TextII.mapIdComp f : id ∘ f = f`

左の `id` は f の出力をそのまま返します。`rw [TextII.mapIdComp]` で終域の恒等写像を消せます。
-/
TheoremDoc TextII.mapIdComp as "TextII.mapIdComp"
/--
`TextII.shiftedSquare x = x ^ 2 - 1`

二乗した出力から 1 を引きます。`unfold TextII.shiftedSquare` で出力の等式を実数の式として扱えます。
-/
DefinitionDoc TextII.shiftedSquare as "TextII.shiftedSquare"
/--
`TextII.mapCompId f : f ∘ id = f`

右の `id` は入力をそのまま f に渡します。`rw [TextII.mapCompId]` で定義域の恒等写像を消せます。
-/
TheoremDoc TextII.mapCompId as "TextII.mapCompId"
/--
`TextII.shiftedRestricted x = TextII.shiftedSquare x.val`

入力を `TextII.NonnegReal` に制限します。`x.property` から非負性を取り出せるので、二乗前の符号が分かります。
-/
DefinitionDoc TextII.shiftedRestricted as "TextII.shiftedRestricted"
/--
`Real.sqrt_nonneg a : 0 ≤ Real.sqrt a`

実数の平方根の値は非負です。`⟨Real.sqrt a, Real.sqrt_nonneg a⟩` で `TextII.NonnegReal` の元を作れます。引数 a の非負性は仮定しません。
-/
TheoremDoc Real.sqrt_nonneg as "Real.sqrt_nonneg"
/--
`TextII.shiftedRange : Set.range TextII.shiftedSquare = Set.Ici (-1 : ℝ)`

実数全体を定義域とする場合の像です。`rw [TextII.shiftedRange]` で出力が現れる条件を `-1 ≤ y` に直せます。
-/
TheoremDoc TextII.shiftedRange as "TextII.shiftedRange"
/--
`TextII.shiftedRestrictedRange : Set.range TextII.shiftedRestricted = Set.Ici (-1 : ℝ)`

非負の入力だけでも同じ区間全体に届きます。`rw [TextII.shiftedRange, TextII.shiftedRestrictedRange]` で制限前後の像を比較できます。
-/
TheoremDoc TextII.shiftedRestrictedRange as "TextII.shiftedRestrictedRange"
/--
`Real.sqrt_sq : 0 ≤ a → Real.sqrt (a ^ 2) = a`

二乗した後に平方根を取ります。`ha : 0 ≤ a` があれば `rw [Real.sqrt_sq ha]` で元の a に戻せます。符号が分からなければ `Real.sqrt_sq_eq_abs` を使います。
-/
TheoremDoc Real.sqrt_sq as "Real.sqrt_sq"
/--
`TextII.shiftedCollision : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b`

異なる入力で値が一致する例が存在します。`rcases TextII.shiftedCollision with ⟨a, b, hne, heq⟩` で入力と二つの条件を取り出せます。
-/
TheoremDoc TextII.shiftedCollision as "TextII.shiftedCollision"
/--
`TextII.doubleMap x = 2 * x`

実数を二倍します。`(TextII.doubleMap ∘ f) x` では f の出力を二倍します。
-/
DefinitionDoc TextII.doubleMap as "TextII.doubleMap"
/--
`TextII.restrictedNoCollision a b : TextII.shiftedRestricted a = TextII.shiftedRestricted b → a = b`

非負の入力に限れば出力から入力が一意に決まります。出力の等式 h から `exact TextII.restrictedNoCollision a b h` で入力の等式を得ます。
-/
TheoremDoc TextII.restrictedNoCollision as "TextII.restrictedNoCollision"
/--
`TextII.addAfterDouble : TextII.addOne ∘ TextII.doubleMap = (fun x : ℝ => 2 * x + 1)`

二倍してから 1 を足します。`rw [TextII.addAfterDouble]` で合成を一つの式に書き換えられます。
-/
TheoremDoc TextII.addAfterDouble as "TextII.addAfterDouble"
/--
`TextII.doubleAfterAdd : TextII.doubleMap ∘ TextII.addOne = (fun x : ℝ => 2 * x + 2)`

先に足した 1 も二倍されます。`rw [TextII.doubleAfterAdd]` で合成を展開後の式に書き換えられます。
-/
TheoremDoc TextII.doubleAfterAdd as "TextII.doubleAfterAdd"
/--
`TextII.differentCompositions : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne`

二倍と加算の順を入れ替えると写像が変わります。両者が等しいという仮定 h から `exact TextII.differentCompositions h` で矛盾を導けます。
-/
TheoremDoc TextII.differentCompositions as "TextII.differentCompositions"
