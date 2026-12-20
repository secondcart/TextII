import Game.Topics.Maps

namespace TextII
set_option autoImplicit false

noncomputable def affine (x : ℝ) : ℝ := 2 * x + 1
noncomputable def affineInv (y : ℝ) : ℝ := (y - 1) / 2

noncomputable def inverseOfSurj {α β : Type*} (f : α → β)
    (hs : Function.Surjective f) (y : β) : α := Classical.choose (hs y)

def oneToTwo (_ : Unit) : Bool := false
def twoToOne (_ : Bool) : Unit := ()
def doubleInt (n : ℤ) : ℤ := 2 * n
noncomputable def squareOnNonneg (x : NonnegReal) : NonnegReal := squareToNonneg x.val

theorem affineInjective : Function.Injective TextII.affine := by
  intro a b hab
  change 2 * a + 1 = 2 * b + 1 at hab
  linarith

theorem affineSurjective : Function.Surjective TextII.affine := by
  intro y
  refine ⟨(y - 1) / 2, ?_⟩
  change 2 * ((y - 1) / 2) + 1 = y
  ring

theorem surjIffRangeUniv {α β : Type*} (f : α → β) : Function.Surjective f ↔ Set.range f = Set.univ := by
  constructor
  intro hf
  ext y
  constructor
  intro hy
  exact True.intro
  intro hy
  exact hf y
  intro h
  intro y
  have hy : y ∈ (Set.univ : Set β) := True.intro
  rw [← h] at hy
  exact hy

theorem squareEqualValues : TextII.squareMap 1 = TextII.squareMap (-1) := by
  unfold TextII.squareMap
  norm_num

theorem squareNotInjective : ¬ Function.Injective TextII.squareMap := by
  intro hf
  have hbad := hf TextII.squareEqualValues
  norm_num at hbad

theorem squareNotSurjective : ¬ Function.Surjective TextII.squareMap := by
  intro hf
  rcases hf (-1) with ⟨x, hx⟩
  change x ^ 2 = -1 at hx
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

theorem affineBijective : Function.Bijective TextII.affine := by
  constructor
  exact TextII.affineInjective
  exact TextII.affineSurjective

theorem bijectiveIffUnique {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∀ y : β, ∃! x : α, f x = y := by
  constructor
  intro hf y
  rcases hf with ⟨hi, hs⟩
  rcases hs y with ⟨x, hx⟩
  refine ⟨x, hx, ?_⟩
  intro z hz
  have heq : f z = f x := hz.trans hx.symm
  exact hi heq
  intro h
  constructor
  intro a b hab
  rcases h (f a) with ⟨x, hx, huniq⟩
  have ha : a = x := huniq a rfl
  have hb : b = x := huniq b hab.symm
  exact ha.trans hb.symm
  intro y
  rcases h y with ⟨x, hx, huniq⟩
  exact ⟨x, hx⟩

theorem affineLeft : TextII.affineInv ∘ TextII.affine = id := by
  funext x
  change (2 * x + 1 - 1) / 2 = x
  ring

theorem affineRight : TextII.affine ∘ TextII.affineInv = id := by
  funext y
  change 2 * ((y - 1) / 2) + 1 = y
  ring

theorem inverseRight {α β : Type*} (f : α → β) (hs : Function.Surjective f) (y : β) : f (TextII.inverseOfSurj f hs y) = y := by
  unfold TextII.inverseOfSurj
  exact Classical.choose_spec (hs y)

theorem inverseLeft {α β : Type*} (f : α → β) (hi : Function.Injective f) (hs : Function.Surjective f) (x : α) : TextII.inverseOfSurj f hs (f x) = x := by
  apply hi
  exact TextII.inverseRight f hs (f x)

theorem injectiveOfLeft {α β : Type*} {f : α → β} {g : β → α} (hl : Function.LeftInverse g f) : Function.Injective f := by
  intro a b hab
  have heq : g (f a) = g (f b) := congrArg g hab
  rw [hl a, hl b] at heq
  exact heq

theorem surjectiveOfRight {α β : Type*} {f : α → β} {g : β → α} (hr : Function.RightInverse g f) : Function.Surjective f := by
  intro y
  refine ⟨g y, ?_⟩
  exact hr y

theorem leftFromComp {α β : Type*} {f : α → β} {g : β → α} (hl : g ∘ f = id) : Function.LeftInverse g f := by
  intro x
  exact congrFun hl x

theorem rightFromComp {α β : Type*} {f : α → β} {g : β → α} (hr : f ∘ g = id) : Function.RightInverse g f := by
  intro y
  exact congrFun hr y

theorem bijectiveIffInverse {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∃ g : β → α, g ∘ f = id ∧ f ∘ g = id := by
  constructor
  intro hf
  rcases hf with ⟨hi, hs⟩
  refine ⟨TextII.inverseOfSurj f hs, ?_, ?_⟩
  funext x
  exact TextII.inverseLeft f hi hs x
  funext y
  exact TextII.inverseRight f hs y
  intro h
  rcases h with ⟨g, hl, hr⟩
  have hleft : Function.LeftInverse g f := TextII.leftFromComp hl
  have hright : Function.RightInverse g f := TextII.rightFromComp hr
  constructor
  exact TextII.injectiveOfLeft hleft
  exact TextII.surjectiveOfRight hright

theorem inverseUnique {α β : Type*} (f : α → β) (g h : β → α) (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h := by
  funext y
  have hl : Function.LeftInverse g f := TextII.leftFromComp hg
  have hr : Function.RightInverse h f := TextII.rightFromComp hh
  have heq : g (f (h y)) = h y := hl (h y)
  rw [hr y] at heq
  exact heq

theorem oneToTwoLeft : TextII.twoToOne ∘ TextII.oneToTwo = id := by
  funext x
  cases x
  rfl

theorem oneToTwoNotRight : TextII.oneToTwo ∘ TextII.twoToOne ≠ id := by
  intro h
  have hbad : false = true := congrFun h true
  cases hbad

theorem doubleIntInjective : Function.Injective TextII.doubleInt := by
  intro a b hab
  change 2 * a = 2 * b at hab
  omega

theorem doubleIntNotSurjective : ¬ Function.Surjective TextII.doubleInt := by
  intro hf
  rcases hf 1 with ⟨n, hn⟩
  change 2 * n = 1 at hn
  omega

theorem nonnegCodomainEqual : TextII.squareToNonneg 1 = TextII.squareToNonneg (-1) := by
  apply Subtype.ext
  exact TextII.squareEqualValues

theorem squareToNonnegNotInjective : ¬ Function.Injective TextII.squareToNonneg := by
  intro hf
  have hbad := hf TextII.nonnegCodomainEqual
  norm_num at hbad

theorem squareToNonnegSurjective : Function.Surjective TextII.squareToNonneg := by
  intro y
  refine ⟨Real.sqrt y.val, ?_⟩
  apply Subtype.ext
  exact Real.sq_sqrt y.property

theorem squareOnNonnegInjective : Function.Injective TextII.squareOnNonneg := by
  intro a b hab
  have hs : a.val ^ 2 = b.val ^ 2 := congrArg Subtype.val hab
  have hr := congrArg Real.sqrt hs
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hr
  apply Subtype.ext
  exact hr

theorem squareOnNonnegSurjective : Function.Surjective TextII.squareOnNonneg := by
  intro y
  refine ⟨⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩, ?_⟩
  apply Subtype.ext
  exact Real.sq_sqrt y.property

theorem squareOnNonnegBijective : Function.Bijective TextII.squareOnNonneg := by
  constructor
  exact TextII.squareOnNonnegInjective
  exact TextII.squareOnNonnegSurjective

end TextII

/--
`Function.Injective f = (∀ ⦃a b⦄, f a = f b → a = b)`

同じ出力を与える入力は高々一つです。証明では `intro a b hab` で二つの入力と出力の等式を取ります。`hi : Function.Injective f` を使うときは、`hi hab` の入力 a, b を Lean が推論します。
-/
DefinitionDoc Function.Injective as "Function.Injective"

/--
`TextII.affine x = 2 * x + 1`

実数を二倍してから 1 を足す写像です。`change 2 * a + 1 = 2 * b + 1 at hab` で、出力の等式を実数の計算に移せます。
-/
DefinitionDoc TextII.affine as "TextII.affine"

/--
`Function.Surjective f = (∀ y, ∃ x, f x = y)`

終域の各 y に対して入力が少なくとも一つあります。`hs : Function.Surjective f` なら、`rcases hs y with ⟨x, hx⟩` で入力と `hx : f x = y` を取り出せます。
-/
DefinitionDoc Function.Surjective as "Function.Surjective"

/--
`TextII.squareEqualValues : TextII.squareMap 1 = TextII.squareMap (-1)`

実数を二乗すると符号の異なるこの二つの入力が同じ値を返します。単射と仮定した `hf` に対し `hf TextII.squareEqualValues` で入力の等式が得られます。
-/
TheoremDoc TextII.squareEqualValues as "TextII.squareEqualValues"

/--
`Function.Bijective f = (Function.Injective f ∧ Function.Surjective f)`

全単射性を示すときは `constructor` で単射と全射に分けます。仮定 `hf` からは `hf.1` で単射性、`hf.2` で全射性を取り出します。
-/
DefinitionDoc Function.Bijective as "Function.Bijective"

/--
`TextII.affineInjective : Function.Injective TextII.affine`

一次写像の値が一致すれば、両辺から 1 を引き、2 で割って入力を復元できます。`h : TextII.affine a = TextII.affine b` なら `TextII.affineInjective h` は `a = b` の証明です。
-/
TheoremDoc TextII.affineInjective as "TextII.affineInjective"

/--
`TextII.affineSurjective : Function.Surjective TextII.affine`

実数のどの値にも届きます。`rcases TextII.affineSurjective y with ⟨x, hx⟩` で、出力 y を与える入力 x とその等式を取れます。
-/
TheoremDoc TextII.affineSurjective as "TextII.affineSurjective"

/--
`TextII.surjIffRangeUniv f : Function.Surjective f ↔ Set.range f = Set.univ`

像が終域全体であることと全射性は同値です。全射性の仮定 `hs` からは `(TextII.surjIffRangeUniv f).mp hs` で集合の等号が得られます。逆向きは `.mpr` です。
-/
TheoremDoc TextII.surjIffRangeUniv as "TextII.surjIffRangeUniv"

/--
`TextII.squareNotInjective : ¬ Function.Injective TextII.squareMap`

定義域を実数全体とすると二乗から符号を復元できません。平方写像を単射とする仮定 `hi` に対し、`TextII.squareNotInjective hi` で矛盾を得ます。
-/
TheoremDoc TextII.squareNotInjective as "TextII.squareNotInjective"

/--
`TextII.squareNotSurjective : ¬ Function.Surjective TextII.squareMap`

終域が実数全体のとき、負の値には届きません。平方写像を全射とする仮定 `hs` から `TextII.squareNotSurjective hs` で矛盾を得ます。
-/
TheoremDoc TextII.squareNotSurjective as "TextII.squareNotSurjective"

/--
`TextII.affineInv y = (y - 1) / 2`

`TextII.affine` の操作を逆順に戻します。`unfold TextII.affineInv` で式を開き、元の写像との合成を計算できます。
-/
DefinitionDoc TextII.affineInv as "TextII.affineInv"

/--
`TextII.affineBijective : Function.Bijective TextII.affine`

実数上の一次写像は各出力をちょうど一度取ります。`TextII.affineBijective.1` は単射性、`TextII.affineBijective.2` は全射性の証明です。
-/
TheoremDoc TextII.affineBijective as "TextII.affineBijective"

/--
`TextII.bijectiveIffUnique f : Function.Bijective f ↔ ∀ y, ∃! x, f x = y`

全単射の仮定 `hf` から `(TextII.bijectiveIffUnique f).mp hf y` で入力の一意存在を得ます。すべての y で一意存在を示したら `.mpr` で全単射性に戻せます。
-/
TheoremDoc TextII.bijectiveIffUnique as "TextII.bijectiveIffUnique"

/--
`Classical.choose (h : ∃ x, P x) : α`

`P : α → Prop` とします。選択公理を使って、存在証明 h が保証する元を一つ選びます。`Classical.choose h` は α の元です。複数の候補のどれが選ばれるかは一般に指定できません。
-/
DefinitionDoc Classical.choose as "Classical.choose"

/--
`Classical.choose_spec h : P (Classical.choose h)`

`h : ∃ x, P x` から選んだ元が P を満たすことを保証します。`exact Classical.choose_spec h` でその性質を証明できます。
-/
TheoremDoc Classical.choose_spec as "Classical.choose_spec"

/--
`TextII.inverseOfSurj f hs y = Classical.choose (hs y)`

`hs : Function.Surjective f` が保証する入力を出力ごとに一つ選び、右逆写像を作ります。`unfold TextII.inverseOfSurj` で選択公理を使う箇所が見えます。
-/
DefinitionDoc TextII.inverseOfSurj as "TextII.inverseOfSurj"

/--
`TextII.inverseRight f hs y : f (TextII.inverseOfSurj f hs y) = y`

全射性 `hs` から選んだ入力に f を適用すると、指定した出力 y に戻ります。`rw [TextII.inverseRight f hs y]` でこの合成を簡約できます。
-/
TheoremDoc TextII.inverseRight as "TextII.inverseRight"

/--
`Function.LeftInverse g f = (∀ x, g (f x) = x)`

g が f の左逆写像であるとは、f の後に g を作用させると入力が戻ることです。`hl : Function.LeftInverse g f` があれば `rw [hl x]` と使えます。
-/
DefinitionDoc Function.LeftInverse as "Function.LeftInverse"

/--
`TextII.inverseLeft f hi hs x : TextII.inverseOfSurj f hs (f x) = x`

全射性 `hs` から選んだ入力は、単射性 `hi` によって元の x に一致します。左側の合成の等号は `funext x` の後に `exact TextII.inverseLeft f hi hs x` で示せます。
-/
TheoremDoc TextII.inverseLeft as "TextII.inverseLeft"

/--
`Function.RightInverse g f = (∀ y, f (g y) = y)`

g が f の右逆写像なら、終域の y を得る入力として `g y` を使えます。`hr : Function.RightInverse g f` に対し、必要な等式は `hr y` です。
-/
DefinitionDoc Function.RightInverse as "Function.RightInverse"

/--
`TextII.injectiveOfLeft : Function.LeftInverse g f → Function.Injective f`

f の値が等しいとき両辺に左逆写像 g を適用すれば入力が一致します。`TextII.injectiveOfLeft hl` は左逆の仮定 `hl` から得た単射性です。
-/
TheoremDoc TextII.injectiveOfLeft as "TextII.injectiveOfLeft"

/--
`TextII.surjectiveOfRight : Function.RightInverse g f → Function.Surjective f`

各 y に対し、右逆写像が入力 `g y` を与えます。右逆の仮定 `hr` だけで `exact TextII.surjectiveOfRight hr` と示せます。
-/
TheoremDoc TextII.surjectiveOfRight as "TextII.surjectiveOfRight"

/--
`TextII.leftFromComp : g ∘ f = id → Function.LeftInverse g f`

`hl : g ∘ f = id` を点ごとの条件に変えます。`TextII.leftFromComp hl x` の結論は `g (f x) = x` です。
-/
TheoremDoc TextII.leftFromComp as "TextII.leftFromComp"

/--
`TextII.rightFromComp : f ∘ g = id → Function.RightInverse g f`

`hr : f ∘ g = id` から `TextII.rightFromComp hr y` で `f (g y) = y` を得ます。引数は f の終域の元です。
-/
TheoremDoc TextII.rightFromComp as "TextII.rightFromComp"

/--
`TextII.bijectiveIffInverse f : Function.Bijective f ↔ ∃ g, g ∘ f = id ∧ f ∘ g = id`

`(TextII.bijectiveIffInverse f).mp hf` で両側の逆写像の存在を得ます。この証明は `TextII.inverseOfSurj` を使います。具体的な逆と二つの等式があれば `.mpr` で全単射性が従います。
-/
TheoremDoc TextII.bijectiveIffInverse as "TextII.bijectiveIffInverse"

/--
`TextII.oneToTwo u = false`

一元型 `Unit` から `Bool` への写像で、唯一の入力 `()` の値は `false` です。`unfold TextII.oneToTwo` で合成の出力を確認できます。
-/
DefinitionDoc TextII.oneToTwo as "TextII.oneToTwo"

/--
`TextII.twoToOne b = ()`

どの真理値も `Unit` の唯一の元に送ります。`unfold TextII.twoToOne` で、入力の違いが出力に残らないことを確かめられます。
-/
DefinitionDoc TextII.twoToOne as "TextII.twoToOne"

/--
`TextII.inverseUnique f g h : g ∘ f = id → f ∘ h = id → g = h`

同じ f に対する左逆 g と右逆 h は一致します。二つの等式 `hg` と `hh` から `exact TextII.inverseUnique f g h hg hh` で示せます。
-/
TheoremDoc TextII.inverseUnique as "TextII.inverseUnique"

/--
`TextII.doubleInt n = 2 * n`

`TextII.doubleInt : ℤ → ℤ` は整数を二倍します。`unfold TextII.doubleInt` で入力と出力の関係を整数の等式に直せます。
-/
DefinitionDoc TextII.doubleInt as "TextII.doubleInt"

/--
`TextII.nonnegCodomainEqual : TextII.squareToNonneg 1 = TextII.squareToNonneg (-1)`

終域を非負実数に替えても、二つの出力は部分型の元として等しくなります。単射の仮定 `hi` に `hi TextII.nonnegCodomainEqual` と適用できます。
-/
TheoremDoc TextII.nonnegCodomainEqual as "TextII.nonnegCodomainEqual"

/--
`TextII.squareOnNonneg x = TextII.squareToNonneg x.val`

定義域と終域はいずれも `TextII.NonnegReal` です。`(TextII.squareOnNonneg x).val` は実数 `x.val ^ 2` に等しく、`x.property` は入力の非負性を示します。
-/
DefinitionDoc TextII.squareOnNonneg as "TextII.squareOnNonneg"

/--
`TextII.doubleIntInjective : Function.Injective TextII.doubleInt`

整数の二倍が等しければ元の整数も等しくなります。出力の等式 `h` に対して `TextII.doubleIntInjective h` を使えます。
-/
TheoremDoc TextII.doubleIntInjective as "TextII.doubleIntInjective"

/--
`TextII.doubleIntNotSurjective : ¬ Function.Surjective TextII.doubleInt`

整数の二倍では奇数に届きません。全射の仮定 `hs` に対して `exact TextII.doubleIntNotSurjective hs` で矛盾を示せます。
-/
TheoremDoc TextII.doubleIntNotSurjective as "TextII.doubleIntNotSurjective"

/--
`TextII.squareToNonnegNotInjective : ¬ Function.Injective TextII.squareToNonneg`

終域だけを非負実数に替えても異なる入力の値が重なります。`TextII.squareToNonnegNotInjective hi` で単射の仮定 `hi` を否定できます。
-/
TheoremDoc TextII.squareToNonnegNotInjective as "TextII.squareToNonnegNotInjective"

/--
`TextII.squareToNonnegSurjective : Function.Surjective TextII.squareToNonneg`

非負の出力はどれも実数の二乗で表せます。`TextII.squareToNonnegSurjective y` は `∃ x, TextII.squareToNonneg x = y` の証明です。
-/
TheoremDoc TextII.squareToNonnegSurjective as "TextII.squareToNonnegSurjective"

/--
`TextII.squareOnNonnegInjective : Function.Injective TextII.squareOnNonneg`

非負の入力は二乗の値から一意に戻ります。`TextII.squareOnNonnegInjective hab` に出力の等式 `hab` を使うと、部分型の元として入力が等しいと分かります。
-/
TheoremDoc TextII.squareOnNonnegInjective as "TextII.squareOnNonnegInjective"

/--
`TextII.squareOnNonnegSurjective : Function.Surjective TextII.squareOnNonneg`

非負の出力 y は非負の入力の二乗にもなります。`rcases TextII.squareOnNonnegSurjective y with ⟨x, hx⟩` で非負の入力 x を得ます。
-/
TheoremDoc TextII.squareOnNonnegSurjective as "TextII.squareOnNonnegSurjective"

/--
`TextII.squareOnNonnegBijective : Function.Bijective TextII.squareOnNonneg`

非負実数上の平方写像には単射性と全射性の両方があります。`(TextII.bijectiveIffInverse TextII.squareOnNonneg).mp TextII.squareOnNonnegBijective` で逆写像の存在を得ます。
-/
TheoremDoc TextII.squareOnNonnegBijective as "TextII.squareOnNonnegBijective"

/--
`TextII.affineLeft : TextII.affineInv ∘ TextII.affine = id`

先に一次写像、次にその逆を作用させると入力が戻ります。`TextII.leftFromComp TextII.affineLeft` で各入力での左逆条件を得ます。
-/
TheoremDoc TextII.affineLeft as "TextII.affineLeft"

/--
`TextII.affineRight : TextII.affine ∘ TextII.affineInv = id`

逆写像で入力を求めてから一次写像を作用させると出力が戻ります。`TextII.rightFromComp TextII.affineRight` で各出力での右逆条件を得ます。
-/
TheoremDoc TextII.affineRight as "TextII.affineRight"

/--
`TextII.oneToTwoLeft : TextII.twoToOne ∘ TextII.oneToTwo = id`

`Unit` から出発し、往復すると元に戻ります。`TextII.leftFromComp TextII.oneToTwoLeft` で左逆条件に直せます。
-/
TheoremDoc TextII.oneToTwoLeft as "TextII.oneToTwoLeft"

/--
`TextII.oneToTwoNotRight : TextII.oneToTwo ∘ TextII.twoToOne ≠ id`

`Bool` から出発すると、往復しても元に戻らない場合があります。右側の合成を恒等写像とする仮定 `h` は `TextII.oneToTwoNotRight h` と矛盾します。
-/
TheoremDoc TextII.oneToTwoNotRight as "TextII.oneToTwoNotRight"

/--
`mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b`

非負の二数の積は非負です。`ha : 0 ≤ a` と `hb : 0 ≤ b` があれば `exact mul_nonneg ha hb` で積の非負性を示せます。
-/
TheoremDoc mul_nonneg as "mul_nonneg"
