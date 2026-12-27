import Game.Topics.NumberConstruction
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Order.Hom.Basic

open Set

namespace TextII
set_option autoImplicit false

theorem shiftLeftInv (n : ℤ) : (n + 1) - 1 = n := by
  omega

theorem shiftRightInv (n : ℤ) : (n - 1) + 1 = n := by
  omega

def shiftEquiv : ℤ ≃ ℤ where
  toFun := fun n => n + 1
  invFun := fun n => n - 1
  left_inv := shiftLeftInv
  right_inv := shiftRightInv

theorem shiftBijective : Function.Bijective TextII.shiftEquiv := by
  constructor
  exact TextII.shiftEquiv.injective
  exact TextII.shiftEquiv.surjective

theorem shiftInverse (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  constructor
  exact TextII.shiftEquiv.symm_apply_apply n
  exact TextII.shiftEquiv.apply_symm_apply n

def PreservesAdd {α β : Type*} [Add α] [Add β] (f : α → β) : Prop :=
  ∀ x y : α, f (x + y) = f x + f y

theorem shiftNotAdd : ¬ TextII.PreservesAdd TextII.shiftEquiv := by
  intro h
  have h0 := h 0 0
  change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at h0
  norm_num at h0

theorem shiftMonotone : Monotone TextII.shiftEquiv := by
  intro x y hxy
  change x + 1 ≤ y + 1
  omega

theorem shiftOrderIff (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  change x + 1 ≤ y + 1 ↔ x ≤ y
  omega

def shiftOrderIso : ℤ ≃o ℤ where
  toEquiv := shiftEquiv
  map_rel_iff' := by
    intro x y
    exact shiftOrderIff x y

theorem shiftOrderIsoApply (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  exact TextII.shiftOrderIff x y

def eqOrder (x y : Bool) : Prop := x = y

def chainOrder (x y : Bool) : Prop := x = y ∨ (x = false ∧ y = true)

theorem eqOrderPartial : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder := by
  refine ⟨?_, ?_, ?_⟩
  intro x
  rfl
  intro x y hxy hyx
  exact hxy
  intro x y z hxy hyz
  exact Eq.trans hxy hyz

theorem chainOrderRefl : TextII.RelRefl TextII.chainOrder := by
  intro x
  left
  rfl

theorem chainOrderAntisymm : TextII.RelAntisymm TextII.chainOrder := by
  intro x y hxy hyx
  rcases hxy with he | ⟨hx, hy⟩
  exact he
  rcases hyx with he | ⟨hyf, hxt⟩
  exact he.symm
  have hbad : false = true := hx.symm.trans hxt
  cases hbad

theorem chainOrderTrans : TextII.RelTrans TextII.chainOrder := by
  intro x y z hxy hyz
  rcases hxy with he | ⟨hx, hy⟩
  subst x
  exact hyz
  rcases hyz with he | ⟨hyf, hz⟩
  subst z
  exact Or.inr ⟨hx, hy⟩
  have hbad : true = false := hy.symm.trans hyf
  cases hbad

def RelPreserving {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) (f : α → β) : Prop :=
  ∀ x y, r x y → s (f x) (f y)

theorem idPreservesOrder : TextII.RelPreserving TextII.eqOrder TextII.chainOrder id := by
  intro x y hxy
  exact Or.inl hxy

theorem idReverseNotPreserving : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder id := by
  intro h
  have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩
  have hbad := h false true hft
  cases hbad

theorem reflectsOrder {α β : Type*} [LinearOrder α] [PartialOrder β] (f : α → β) (hf : Function.Injective f) (hm : Monotone f) (x y : α) (hxy : f x ≤ f y) : x ≤ y := by
  by_contra hn
  have hyx : y < x := lt_of_not_ge hn
  have hfyx : f y ≤ f x := hm (le_of_lt hyx)
  have he : f x = f y := le_antisymm hxy hfyx
  have heq : x = y := hf he
  exact hn (le_of_eq heq)

theorem inverseMonotone {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  intro u v huv
  apply TextII.reflectsOrder e e.injective hm
  rw [e.apply_symm_apply u, e.apply_symm_apply v]
  exact huv

abbrev EvenInt := {z : ℤ // ∃ n : ℤ, z = 2 * n}

theorem evenSix : Nonempty TextII.EvenInt := by
  refine ⟨⟨6, ?_⟩⟩
  refine ⟨3, ?_⟩
  norm_num

theorem evenAddClosed (x y : TextII.EvenInt) : ∃ n : ℤ, x.val + y.val = 2 * n := by
  rcases x.property with ⟨m, hm⟩
  rcases y.property with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  rw [hm, hn]
  ring

instance : Add EvenInt where
  add x y := ⟨x.val + y.val, evenAddClosed x y⟩

def evenDouble (n : ℤ) : EvenInt := ⟨2 * n, ⟨n, rfl⟩⟩

theorem evenDoubleInj : Function.Injective TextII.evenDouble := by
  intro m n h
  have hv := congrArg Subtype.val h
  change 2 * m = 2 * n at hv
  omega

theorem evenDoubleSurj : Function.Surjective TextII.evenDouble := by
  intro z
  rcases z.property with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  exact hn.symm

theorem evenDoubleBijective : Function.Bijective TextII.evenDouble := by
  constructor
  exact TextII.evenDoubleInj
  exact TextII.evenDoubleSurj

theorem evenDoubleAdd : TextII.PreservesAdd TextII.evenDouble := by
  intro m n
  apply Subtype.ext
  change 2 * (m + n) = 2 * m + 2 * n
  ring

noncomputable def evenEquiv : ℤ ≃ EvenInt := Equiv.ofBijective evenDouble evenDoubleBijective

theorem inversePreservesAdd {α β : Type*} [Add α] [Add β] (e : α ≃ β) (h : TextII.PreservesAdd e) : TextII.PreservesAdd e.symm := by
  intro u v
  apply e.injective
  rw [h (e.symm u) (e.symm v)]
  rw [e.apply_symm_apply (u + v), e.apply_symm_apply u, e.apply_symm_apply v]

theorem evenInverseAdd : TextII.PreservesAdd TextII.evenEquiv.symm := by
  apply TextII.inversePreservesAdd
  exact TextII.evenDoubleAdd

noncomputable def evenAddEquiv : ℤ ≃+ EvenInt where
  toEquiv := evenEquiv
  map_add' := evenDoubleAdd

theorem evenAddIsoMap (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  exact TextII.evenAddEquiv.map_add m n

theorem doubleNotMul : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  intro h
  have he := h 1 1
  change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he
  norm_num at he

theorem oneNotEven : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  intro h
  rcases h with ⟨n, hn⟩
  omega

theorem mulUnitImage (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) (y : TextII.EvenInt) : (f 1).val * y.val = y.val := by
  rcases hs y with ⟨n, hn⟩
  have he := hm 1 n
  rw [one_mul, hn] at he
  exact he.symm

theorem noMulSurj (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) : False := by
  have he := TextII.mulUnitImage f hs hm (TextII.evenDouble 1)
  change (f 1).val * 2 = 2 at he
  have hone : (f 1).val = 1 := by omega
  have hev := (f 1).property
  rw [hone] at hev
  exact TextII.oneNotEven hev

theorem noMultiplicativeBijection : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMulSurj f hf.2 hm

theorem posOneLeast (n : TextII.PosNat) : TextII.posOne ≤ n := by
  have hn := n.property
  change 1 ≤ n.val
  omega

theorem monotoneImageLeast {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (hm : Monotone f) (hs : Function.Surjective f) (a : α) (ha : ∀ x : α, a ≤ x) (y : β) : f a ≤ y := by
  rcases hs y with ⟨x, hx⟩
  have hax : a ≤ x := ha x
  have hfx : f a ≤ f x := hm hax
  rw [hx] at hfx
  exact hfx

theorem noMonotoneSurj (f : TextII.PosNat → ℤ) (hm : Monotone f) (hs : Function.Surjective f) : False := by
  have h := TextII.monotoneImageLeast f hm hs TextII.posOne TextII.posOneLeast (f TextII.posOne - 1)
  omega

theorem noOrderBijection : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMonotoneSurj f hm hf.2

theorem sameSizeNotOrder : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f) := by
  constructor
  exact TextII.posNatSameSizeInt
  exact TextII.noOrderBijection

def AddIsoExists (α β : Type*) [Add α] [Add β] : Prop := Nonempty (α ≃+ β)

theorem addIsoRefl (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  exact ⟨AddEquiv.refl α⟩

theorem addIsoSymm {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

theorem addIsoTrans {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  rcases h₁ with ⟨e⟩
  rcases h₂ with ⟨f⟩
  exact ⟨e.trans f⟩

theorem intEvenAddIso : TextII.AddIsoExists ℤ TextII.EvenInt := by
  exact ⟨TextII.evenAddEquiv⟩

end TextII

/--
`TextII.shiftEquiv n = n + 1`

`TextII.shiftEquiv.symm n` は n から 1 を引きます。正逆どちらの合成でも元に戻るので、整数全体を一つずつ移しても重複や漏れがありません。
-/
DefinitionDoc TextII.shiftEquiv as "TextII.shiftEquiv"

/--
`TextII.PreservesAdd f = (∀ x y, f (x + y) = f x + f y)`

`h : TextII.PreservesAdd f` なら `rw [h x y]` で和の像を像の和に直せます。定義域と終域のそれぞれに加法があれば使えます。
-/
DefinitionDoc TextII.PreservesAdd as "TextII.PreservesAdd"

/--
`TextII.shiftOrderIso : ℤ ≃o ℤ`

整数に 1 を足す全単射に、順序を両向きに移せる証明を添えました。`TextII.shiftOrderIso.symm` は 1 を引く順序同型です。
-/
DefinitionDoc TextII.shiftOrderIso as "TextII.shiftOrderIso"

/--
`TextII.eqOrder x y = (x = y)`

`Bool` の等しい二元だけを比較できる順序です。`false` と `true` はどちらの向きにも比較できません。
-/
DefinitionDoc TextII.eqOrder as "TextII.eqOrder"

/--
`TextII.chainOrder x y = (x = y ∨ (x = false ∧ y = true))`

等号に `false` から `true` への比較を加えた順序です。`rcases h with he | ⟨hx, hy⟩` で二つの場合を区別できます。
-/
DefinitionDoc TextII.chainOrder as "TextII.chainOrder"

/--
`TextII.RelPreserving r s f = (∀ x y, r x y → s (f x) (f y))`

`h x y hxy` は、入力側の関係 `hxy : r x y` を出力側の関係に移します。反対向きの推論には別の根拠が要ります。
-/
DefinitionDoc TextII.RelPreserving as "TextII.RelPreserving"

/--
`TextII.EvenInt = {z : ℤ // ∃ n : ℤ, z = 2 * n}`

`z.val` は整数、`z.property` はその整数が偶数である証明です。`↑z` と表示されるのは整数の部分です。
-/
DefinitionDoc TextII.EvenInt as "TextII.EvenInt"

/--
`TextII.evenDouble n = (⟨2 * n, ⟨n, rfl⟩⟩ : TextII.EvenInt)`

入力 n は 2n の偶数性を示す証人にもなります。`(TextII.evenDouble n).val` の値は `2 * n` です。
-/
DefinitionDoc TextII.evenDouble as "TextII.evenDouble"

/--
`TextII.evenEquiv : ℤ ≃ TextII.EvenInt`

`Equiv.ofBijective` に倍写像とその全単射性を渡したものです。逆写像 `TextII.evenEquiv.symm` は偶数にその半分を対応させます。
-/
DefinitionDoc TextII.evenEquiv as "TextII.evenEquiv"

/--
`TextII.evenAddEquiv : ℤ ≃+ TextII.EvenInt`

整数をその 2 倍に送る加法同型です。`TextII.evenAddEquiv.map_add m n` で加法を保つ等式を取り出せます。
-/
DefinitionDoc TextII.evenAddEquiv as "TextII.evenAddEquiv"

/--
`TextII.AddIsoExists α β = Nonempty (α ≃+ β)`

加法同型が少なくとも一つあるという命題です。`rcases h with ⟨e⟩` で同型を取り出し、逆を取ったり合成したりできます。
-/
DefinitionDoc TextII.AddIsoExists as "TextII.AddIsoExists"

/--
`OrderIso α β = (α ≃o β)`

順序同型 `e : α ≃o β` は全単射に `e x ≤ e y ↔ x ≤ y` という条件を添えたものです。`e.symm` も順序を保ちます。
-/
DefinitionDoc OrderIso as "OrderIso"

/--
`AddEquiv α β = (α ≃+ β)`

`e : α ≃+ β` は加法を保つ全単射です。`e.map_add x y` は和の像を計算し、`e.symm` は逆向きの加法同型を表します。
-/
DefinitionDoc AddEquiv as "AddEquiv"

/--
`TextII.shiftLeftInv n : (n + 1) - 1 = n`

`rw [TextII.shiftLeftInv n]` で、先に 1 を足してから 1 を引いた式を元の整数に戻せます。
-/
TheoremDoc TextII.shiftLeftInv as "TextII.shiftLeftInv"

/--
`TextII.shiftRightInv n : (n - 1) + 1 = n`

行き先 n から逆にたどると入力は `n - 1` です。`TextII.shiftRightInv n` は、その入力が確かに n に送られることを示します。
-/
TheoremDoc TextII.shiftRightInv as "TextII.shiftRightInv"

/--
`TextII.shiftBijective : Function.Bijective TextII.shiftEquiv`

整数を 1 だけ移す写像の単射性は `TextII.shiftBijective.1`、全射性は `TextII.shiftBijective.2` で使えます。
-/
TheoremDoc TextII.shiftBijective as "TextII.shiftBijective"

/--
`TextII.shiftInverse n : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n`

`(TextII.shiftInverse n).1` は写してから戻す等式、`(TextII.shiftInverse n).2` は戻してから写す等式です。
-/
TheoremDoc TextII.shiftInverse as "TextII.shiftInverse"

/--
`TextII.shiftNotAdd : ¬ TextII.PreservesAdd TextII.shiftEquiv`

和を移すと 1 を一度、各項を移すと 1 を二度足します。`TextII.shiftNotAdd h` は、この写像が加法を保つという仮定から矛盾を導きます。
-/
TheoremDoc TextII.shiftNotAdd as "TextII.shiftNotAdd"

/--
`TextII.shiftMonotone : Monotone TextII.shiftEquiv`

`h : x ≤ y` なら `TextII.shiftMonotone h` は両方を 1 ずつ移した後の不等式です。
-/
TheoremDoc TextII.shiftMonotone as "TextII.shiftMonotone"

/--
`TextII.shiftOrderIff x y : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y`

`.mp` は出力の順序を入力に反映し、`.mpr` は入力の順序を出力に保存します。
-/
TheoremDoc TextII.shiftOrderIff as "TextII.shiftOrderIff"

/--
`TextII.shiftOrderIsoApply x y : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y`

`rw [TextII.shiftOrderIsoApply]` で、整数を一つずつ移した後の比較を元の比較に戻せます。
-/
TheoremDoc TextII.shiftOrderIsoApply as "TextII.shiftOrderIsoApply"

/--
`TextII.eqOrderPartial : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder`

等号だけの順序の三条件です。`rcases TextII.eqOrderPartial with ⟨hr, ha, ht⟩` として反射性・反対称性・推移性を取り出せます。
-/
TheoremDoc TextII.eqOrderPartial as "TextII.eqOrderPartial"

/--
`TextII.chainOrderRefl : TextII.RelRefl TextII.chainOrder`

`TextII.chainOrderRefl x` は、等号の側を使って x が自分自身と比較できることを示します。
-/
TheoremDoc TextII.chainOrderRefl as "TextII.chainOrderRefl"

/--
`TextII.chainOrderAntisymm : TextII.RelAntisymm TextII.chainOrder`

二元の鎖で両向きの比較があれば、`TextII.chainOrderAntisymm x y hxy hyx` から `x = y` が得られます。
-/
TheoremDoc TextII.chainOrderAntisymm as "TextII.chainOrderAntisymm"

/--
`TextII.chainOrderTrans : TextII.RelTrans TextII.chainOrder`

`TextII.chainOrderTrans x y z hxy hyz` は二つの比較をつなぎます。真に上がる段は `false` から `true` への一段だけです。
-/
TheoremDoc TextII.chainOrderTrans as "TextII.chainOrderTrans"

/--
`TextII.idPreservesOrder : TextII.RelPreserving TextII.eqOrder TextII.chainOrder id`

入力で等しい二元は鎖の中でも比較できます。`TextII.idPreservesOrder x y h` は等号を選言の左側に入れます。
-/
TheoremDoc TextII.idPreservesOrder as "TextII.idPreservesOrder"

/--
`TextII.idReverseNotPreserving : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder id`

鎖の中の比較 `TextII.chainOrder false true` は等号に戻せません。逆写像に順序保存を要求したときの反例です。
-/
TheoremDoc TextII.idReverseNotPreserving as "TextII.idReverseNotPreserving"

/--
`TextII.reflectsOrder f hf hm x y : f x ≤ f y → x ≤ y`

定義域は全順序、終域は半順序です。`hf : Function.Injective f` と `hm : Monotone f` を渡せば出力の比較から入力の比較に戻れます。全射性は不要です。
-/
TheoremDoc TextII.reflectsOrder as "TextII.reflectsOrder"

/--
`TextII.inverseMonotone e : Monotone e → Monotone e.symm`

`e : α ≃ β` の定義域が全順序、終域が半順序のときに使います。`TextII.inverseMonotone e hm huv` で出力側の比較を逆写像で戻します。
-/
TheoremDoc TextII.inverseMonotone as "TextII.inverseMonotone"

/--
`TextII.evenSix : Nonempty TextII.EvenInt`

6 を 3 の 2 倍と書いて偶数の型に元があると示しました。`rcases TextII.evenSix with ⟨x⟩` で存在証明から偶数を一つ取り出せます。
-/
TheoremDoc TextII.evenSix as "TextII.evenSix"

/--
`TextII.evenAddClosed x y : ∃ n : ℤ, x.val + y.val = 2 * n`

`x y : TextII.EvenInt` の和も偶数です。`⟨x.val + y.val, TextII.evenAddClosed x y⟩` で偶数の型の中に和を作れます。
-/
TheoremDoc TextII.evenAddClosed as "TextII.evenAddClosed"

/--
`TextII.evenDoubleInj : Function.Injective TextII.evenDouble`

`h : TextII.evenDouble m = TextII.evenDouble n` に `TextII.evenDoubleInj h` を使うと `m = n` です。
-/
TheoremDoc TextII.evenDoubleInj as "TextII.evenDoubleInj"

/--
`TextII.evenDoubleSurj : Function.Surjective TextII.evenDouble`

任意の偶数 z に対し、`rcases TextII.evenDoubleSurj z with ⟨n, hn⟩` で、2 倍すると z になる整数 n が得られます。
-/
TheoremDoc TextII.evenDoubleSurj as "TextII.evenDoubleSurj"

/--
`TextII.evenDoubleBijective : Function.Bijective TextII.evenDouble`

整数から偶数全体への単射性と全射性を組にした証明です。`Equiv.ofBijective TextII.evenDouble TextII.evenDoubleBijective` で逆写像も備えた対応にできます。
-/
TheoremDoc TextII.evenDoubleBijective as "TextII.evenDoubleBijective"

/--
`TextII.evenDoubleAdd : TextII.PreservesAdd TextII.evenDouble`

`TextII.evenDoubleAdd m n` は 2(m + n) と 2m + 2n が `TextII.EvenInt` の元として等しいことを示します。
-/
TheoremDoc TextII.evenDoubleAdd as "TextII.evenDoubleAdd"

/--
`TextII.inversePreservesAdd e : TextII.PreservesAdd e → TextII.PreservesAdd e.symm`

`e : α ≃ β` と加法保存の証明 h があれば、`TextII.inversePreservesAdd e h u v` で逆写像も和を保つと分かります。結合法則や交換法則は不要です。
-/
TheoremDoc TextII.inversePreservesAdd as "TextII.inversePreservesAdd"

/--
`TextII.evenInverseAdd : TextII.PreservesAdd TextII.evenEquiv.symm`

偶数の和を半分にする操作は、各項を半分にして足す操作と一致します。`TextII.evenInverseAdd u v` がこの等式です。
-/
TheoremDoc TextII.evenInverseAdd as "TextII.evenInverseAdd"

/--
`TextII.evenAddIsoMap m n : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n`

`rw [TextII.evenAddIsoMap]` で像の和に書き換えられます。右辺の加法は `TextII.EvenInt` 上の加法です。
-/
TheoremDoc TextII.evenAddIsoMap as "TextII.evenAddIsoMap"

/--
`TextII.doubleNotMul : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val)`

`TextII.evenDouble` による積の像は 2mn、像の積は 4mn です。この結論が直接扱う写像は 2 倍写像だけです。
-/
TheoremDoc TextII.doubleNotMul as "TextII.doubleNotMul"

/--
`TextII.oneNotEven : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n`

整数 1 が偶数だとする仮定 `h` を `TextII.oneNotEven h` に渡すと矛盾を得ます。
-/
TheoremDoc TextII.oneNotEven as "TextII.oneNotEven"

/--
`TextII.mulUnitImage f : Function.Surjective f → (∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) → ∀ y : TextII.EvenInt, (f 1).val * y.val = y.val`

`TextII.mulUnitImage f hs hm y` は全射性と乗法保存から得られます。y を像として書き、整数側で `1 * n = n` を使います。
-/
TheoremDoc TextII.mulUnitImage as "TextII.mulUnitImage"

/--
`TextII.noMulSurj f : Function.Surjective f → (∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) → False`

`TextII.noMulSurj f hs hm` で候補 f を退けられます。2 を固定する左単位元は整数として 1 に限られ、偶数にはなりません。
-/
TheoremDoc TextII.noMulSurj as "TextII.noMulSurj"

/--
`TextII.noMultiplicativeBijection : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val`

`⟨f, hf, hm⟩` をこの否定に渡すと矛盾します。倍写像以外も含めて、乗法を保つ全単射は存在しません。
-/
TheoremDoc TextII.noMultiplicativeBijection as "TextII.noMultiplicativeBijection"

/--
`TextII.posOneLeast n : TextII.posOne ≤ n`

`n : TextII.PosNat` なら `n.property` は値の正値性です。この条件から 1 が正の自然数全体の最小元だと分かります。
-/
TheoremDoc TextII.posOneLeast as "TextII.posOneLeast"

/--
`TextII.monotoneImageLeast f : Monotone f → Function.Surjective f → ∀ a, (∀ x, a ≤ x) → ∀ y, f a ≤ y`

二つの前順序の間で使えます。`TextII.monotoneImageLeast f hm hs a ha y` は、最小元 a の像と任意の y の比較です。全射性で y の原像を取ります。
-/
TheoremDoc TextII.monotoneImageLeast as "TextII.monotoneImageLeast"

/--
`TextII.noMonotoneSurj f : Monotone f → Function.Surjective f → False`

`f : TextII.PosNat → ℤ` が単調な全射なら、1 の像は整数の最小元になります。`f TextII.posOne - 1` を考えると矛盾します。
-/
TheoremDoc TextII.noMonotoneSurj as "TextII.noMonotoneSurj"

/--
`TextII.noOrderBijection : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f`

`TextII.noOrderBijection ⟨f, hf, hm⟩` で、通常の順序を保つ全単射の候補を排除できます。
-/
TheoremDoc TextII.noOrderBijection as "TextII.noOrderBijection"

/--
`TextII.sameSizeNotOrder : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f)`

`TextII.sameSizeNotOrder.1` は全単射が存在すること、`TextII.sameSizeNotOrder.2` はそのどれも通常の順序を保てないことです。
-/
TheoremDoc TextII.sameSizeNotOrder as "TextII.sameSizeNotOrder"

/--
`TextII.addIsoRefl α : TextII.AddIsoExists α α`

`AddEquiv.refl α` が恒等写像を使った証人です。加法が定義された任意の型に適用できます。
-/
TheoremDoc TextII.addIsoRefl as "TextII.addIsoRefl"

/--
`TextII.addIsoSymm : TextII.AddIsoExists α β → TextII.AddIsoExists β α`

`TextII.addIsoSymm h` は、h から取り出した加法同型の逆 `e.symm` を使って向きを反転します。
-/
TheoremDoc TextII.addIsoSymm as "TextII.addIsoSymm"

/--
`TextII.addIsoTrans : TextII.AddIsoExists α β → TextII.AddIsoExists β γ → TextII.AddIsoExists α γ`

`TextII.addIsoTrans h₁ h₂` で同型の存在をつなぎます。`e.trans f` の適用順は e が先、f が後です。
-/
TheoremDoc TextII.addIsoTrans as "TextII.addIsoTrans"

/--
`TextII.intEvenAddIso : TextII.AddIsoExists ℤ TextII.EvenInt`

`TextII.evenAddEquiv` がこの命題の証人です。`TextII.addIsoSymm TextII.intEvenAddIso` で偶数全体から整数への加法同型の存在も得られます。
-/
TheoremDoc TextII.intEvenAddIso as "TextII.intEvenAddIso"

/--
`AddEquiv.refl α : α ≃+ α`

加法がある型で、各元をそのまま返す加法同型です。`⟨AddEquiv.refl α⟩` が `TextII.AddIsoExists α α` の証明になります。
-/
TheoremDoc AddEquiv.refl as "AddEquiv.refl"
