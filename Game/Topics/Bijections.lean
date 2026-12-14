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
  apply Set.ext
  intro y
  change (∃ x, f x = y) ↔ True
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
  have hbad : (1 : ℝ) = -1 := hf TextII.squareEqualValues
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
  exact congrArg (fun k : α → α => k x) hl

theorem rightFromComp {α β : Type*} {f : α → β} {g : β → α} (hr : f ∘ g = id) : Function.RightInverse g f := by
  intro y
  exact congrArg (fun k : β → β => k y) hr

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
  have hbad : false = true := congrArg (fun k : Bool → Bool => k true) h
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
  have hbad : (1 : ℝ) = -1 := hf TextII.nonnegCodomainEqual
  norm_num at hbad

theorem squareToNonnegSurjective : Function.Surjective TextII.squareToNonneg := by
  intro y
  refine ⟨Real.sqrt y.val, ?_⟩
  apply Subtype.ext
  change (Real.sqrt y.val) ^ 2 = y.val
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
  change (Real.sqrt y.val) ^ 2 = y.val
  exact Real.sq_sqrt y.property

theorem squareOnNonnegBijective : Function.Bijective TextII.squareOnNonneg := by
  constructor
  exact TextII.squareOnNonnegInjective
  exact TextII.squareOnNonnegSurjective

end TextII

/-- Function.Injective：単射性は、出力の等号から入力の等号を導く性質です。Leanでは入力は暗黙引数ですが、intro で導入できます。 -/
DefinitionDoc Function.Injective as "Function.Injective"
/-- TextII.affine：affine は実数を 2x+1 に対応させる写像です。出力の等号から入力の等号を導きます。 -/
DefinitionDoc TextII.affine as "TextII.affine"
/-- Function.Surjective：全射性は終域のすべての元に対して入力が存在する性質です。入力は出力 y に応じて選べます。 -/
DefinitionDoc Function.Surjective as "Function.Surjective"
/-- TextII.squareEqualValues：異なる入力 1 と -1 が同じ値を取ることを使います。hf の暗黙引数は出力の等号から推論されます。 -/
TheoremDoc TextII.squareEqualValues as "TextII.squareEqualValues"
/-- Function.Bijective：二つの性質を別々に証明してから、一つの全単射性の証明にまとめます。 -/
DefinitionDoc Function.Bijective as "Function.Bijective"
/-- TextII.affineInjective：二つの性質を別々に証明してから、一つの全単射性の証明にまとめます。 -/
TheoremDoc TextII.affineInjective as "TextII.affineInjective"
/-- TextII.affineSurjective：二つの性質を別々に証明してから、一つの全単射性の証明にまとめます。 -/
TheoremDoc TextII.affineSurjective as "TextII.affineSurjective"
/-- TextII.surjIffRangeUniv：二つの性質を別々に証明してから、一つの全単射性の証明にまとめます。 -/
TheoremDoc TextII.surjIffRangeUniv as "TextII.surjIffRangeUniv"
/-- TextII.squareNotInjective：二つの性質を別々に証明してから、一つの全単射性の証明にまとめます。 -/
TheoremDoc TextII.squareNotInjective as "TextII.squareNotInjective"
/-- TextII.squareNotSurjective：二つの性質を別々に証明してから、一つの全単射性の証明にまとめます。 -/
TheoremDoc TextII.squareNotSurjective as "TextII.squareNotSurjective"
/-- TextII.affineInv：一次写像の逆の候補は y ↦ (y-1)/2 です。まず g ∘ f = id を確認します。 -/
DefinitionDoc TextII.affineInv as "TextII.affineInv"
/-- TextII.affineBijective：一次写像の逆の候補は y ↦ (y-1)/2 です。まず g ∘ f = id を確認します。 -/
TheoremDoc TextII.affineBijective as "TextII.affineBijective"
/-- TextII.bijectiveIffUnique：一次写像の逆の候補は y ↦ (y-1)/2 です。まず g ∘ f = id を確認します。 -/
TheoremDoc TextII.bijectiveIffUnique as "TextII.bijectiveIffUnique"
/-- Classical.choose_spec：Classical.choose h は存在証明 h から対象を選びます。選んだ対象の性質は Classical.choose_spec h で得ます。選択は一般に計算アルゴリズムを与えません。 -/
TheoremDoc Classical.choose_spec as "Classical.choose_spec"
/-- TextII.inverseOfSurj：inverseOfSurj f hs y は全射性 hs が保証する入力から一つを選ぶ noncomputable def です。ここでは単射性は仮定しません。 -/
DefinitionDoc TextII.inverseOfSurj as "TextII.inverseOfSurj"
/-- TextII.inverseRight：全射性で選んだ入力が元の入力と一致することを、単射性を使って示します。 -/
TheoremDoc TextII.inverseRight as "TextII.inverseRight"
/-- Function.LeftInverse：左逆写像の条件は任意の x について g (f x) = x です。講座の calc を一手ずつの書き換えに直しています。 -/
DefinitionDoc Function.LeftInverse as "Function.LeftInverse"
/-- TextII.inverseLeft：左逆写像の条件は任意の x について g (f x) = x です。講座の calc を一手ずつの書き換えに直しています。 -/
TheoremDoc TextII.inverseLeft as "TextII.inverseLeft"
/-- Function.RightInverse：右逆写像の条件は任意の y について f (g y) = y です。 -/
DefinitionDoc Function.RightInverse as "Function.RightInverse"
/-- TextII.injectiveOfLeft：補助定理を組み合わせて、教科書の定理14.3の両方向を証明します。 -/
TheoremDoc TextII.injectiveOfLeft as "TextII.injectiveOfLeft"
/-- TextII.surjectiveOfRight：補助定理を組み合わせて、教科書の定理14.3の両方向を証明します。 -/
TheoremDoc TextII.surjectiveOfRight as "TextII.surjectiveOfRight"
/-- TextII.leftFromComp：補助定理を組み合わせて、教科書の定理14.3の両方向を証明します。 -/
TheoremDoc TextII.leftFromComp as "TextII.leftFromComp"
/-- TextII.rightFromComp：補助定理を組み合わせて、教科書の定理14.3の両方向を証明します。 -/
TheoremDoc TextII.rightFromComp as "TextII.rightFromComp"
/-- TextII.bijectiveIffInverse：左逆写像 g と右逆写像 h があれば、その二つは等しくなります。講座の合成による calc 証明と同じ推論を、点ごとの等式で行います。 -/
TheoremDoc TextII.bijectiveIffInverse as "TextII.bijectiveIffInverse"
/-- TextII.oneToTwo：Unit は一元型、Bool は二元型です。oneToTwo は false を返し、twoToOne は () を返します。 -/
DefinitionDoc TextII.oneToTwo as "TextII.oneToTwo"
/-- TextII.twoToOne：Unit は一元型、Bool は二元型です。oneToTwo は false を返し、twoToOne は () を返します。 -/
DefinitionDoc TextII.twoToOne as "TextII.twoToOne"
/-- TextII.inverseUnique：Unit は一元型、Bool は二元型です。oneToTwo は false を返し、twoToOne は () を返します。 -/
TheoremDoc TextII.inverseUnique as "TextII.inverseUnique"
/-- TextII.doubleInt：doubleInt は整数から整数への写像 n ↦ 2n です。 -/
DefinitionDoc TextII.doubleInt as "TextII.doubleInt"
/-- TextII.nonnegCodomainEqual：終域を非負実数に変更した平方写像について、単射性の否定を証明します。 -/
TheoremDoc TextII.nonnegCodomainEqual as "TextII.nonnegCodomainEqual"
/-- TextII.squareOnNonneg：定義域と終域の両方を非負実数にした squareOnNonneg を考えます。 -/
DefinitionDoc TextII.squareOnNonneg as "TextII.squareOnNonneg"
/-- TextII.doubleIntInjective：定義域と終域の両方を非負実数にした squareOnNonneg を考えます。 -/
TheoremDoc TextII.doubleIntInjective as "TextII.doubleIntInjective"
/-- TextII.doubleIntNotSurjective：定義域と終域の両方を非負実数にした squareOnNonneg を考えます。 -/
TheoremDoc TextII.doubleIntNotSurjective as "TextII.doubleIntNotSurjective"
/-- TextII.squareToNonnegNotInjective：定義域と終域の両方を非負実数にした squareOnNonneg を考えます。 -/
TheoremDoc TextII.squareToNonnegNotInjective as "TextII.squareToNonnegNotInjective"
/-- TextII.squareToNonnegSurjective：定義域と終域の両方を非負実数にした squareOnNonneg を考えます。 -/
TheoremDoc TextII.squareToNonnegSurjective as "TextII.squareToNonnegSurjective"
/-- TextII.squareOnNonnegInjective：二つの性質を組み合わせて、非負実数上の平方写像が全単射であることを示します。 -/
TheoremDoc TextII.squareOnNonnegInjective as "TextII.squareOnNonnegInjective"
/-- TextII.squareOnNonnegSurjective：二つの性質を組み合わせて、非負実数上の平方写像が全単射であることを示します。 -/
TheoremDoc TextII.squareOnNonnegSurjective as "TextII.squareOnNonnegSurjective"
/-- TextII.squareOnNonnegBijective：非負実数上の平方写像について、定理14.3を再利用します。 -/
TheoremDoc TextII.squareOnNonnegBijective as "TextII.squareOnNonnegBijective"
/-- TextII.affineLeft：非負実数上の平方写像について、定理14.3を再利用します。 -/
TheoremDoc TextII.affineLeft as "TextII.affineLeft"
/-- TextII.affineRight：非負実数上の平方写像について、定理14.3を再利用します。 -/
TheoremDoc TextII.affineRight as "TextII.affineRight"
/-- TextII.oneToTwoLeft：非負実数上の平方写像について、定理14.3を再利用します。 -/
TheoremDoc TextII.oneToTwoLeft as "TextII.oneToTwoLeft"
/-- TextII.oneToTwoNotRight：非負実数上の平方写像について、定理14.3を再利用します。 -/
TheoremDoc TextII.oneToTwoNotRight as "TextII.oneToTwoNotRight"
