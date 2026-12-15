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
  change TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y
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

theorem idPreservesOrder : TextII.RelPreserving TextII.eqOrder TextII.chainOrder (fun x => x) := by
  intro x y hxy
  change x = y at hxy
  change x = y ∨ (x = false ∧ y = true)
  exact Or.inl hxy

theorem idReverseNotPreserving : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder (fun x => x) := by
  intro h
  have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩
  have hbad := h false true hft
  change false = true at hbad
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
  have hv := congrArg (fun z : TextII.EvenInt => z.val) h
  change 2 * m = 2 * n at hv
  omega

theorem evenDoubleSurj : Function.Surjective TextII.evenDouble := by
  intro z
  rcases z.property with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  change 2 * n = z.val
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
  change TextII.PreservesAdd TextII.evenDouble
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
  exact TextII.exercise18_5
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

/-- 整数に1を足す全単射。逆写像は1を引く。 -/
DefinitionDoc TextII.shiftEquiv as "TextII.shiftEquiv"
/-- 加法という二項演算を保つ条件。結合法則や交換法則は仮定しない。 -/
DefinitionDoc TextII.PreservesAdd as "TextII.PreservesAdd"
/-- 整数を1だけ移動する順序同型。 -/
DefinitionDoc TextII.shiftOrderIso as "TextII.shiftOrderIso"
/-- 等号だけを認める二元集合の半順序。 -/
DefinitionDoc TextII.eqOrder as "TextII.eqOrder"
/-- 等号と false から true への関係を認める半順序。 -/
DefinitionDoc TextII.chainOrder as "TextII.chainOrder"
/-- 二項関係を正方向に保つ写像の条件。 -/
DefinitionDoc TextII.RelPreserving as "TextII.RelPreserving"
/-- 偶数全体の部分型。値と偶数である証明を持つ。 -/
DefinitionDoc TextII.EvenInt as "TextII.EvenInt"
/-- 整数を2倍して偶数全体に送る写像。 -/
DefinitionDoc TextII.evenDouble as "TextII.evenDouble"
/-- 2倍写像の全単射性から逆写像も備える Equiv を作る。 -/
DefinitionDoc TextII.evenEquiv as "TextII.evenEquiv"
/-- 全単射と加法保存をまとめた加法同型。 -/
DefinitionDoc TextII.evenAddEquiv as "TextII.evenAddEquiv"
/-- 加法同型写像が少なくとも一つ存在するという命題。 -/
DefinitionDoc TextII.AddIsoExists as "TextII.AddIsoExists"
/-- 全単射と順序の保存・反映をまとめる型。記法は ≃o。 -/
DefinitionDoc OrderIso as "OrderIso"
/-- 全単射と加法の保存をまとめる型。記法は ≃+。 -/
DefinitionDoc AddEquiv as "AddEquiv"
/-- 1だけ移動する写像の左逆。 -/
TheoremDoc TextII.shiftLeftInv as "TextII.shiftLeftInv"
/-- 1だけ移動する写像の右逆。 -/
TheoremDoc TextII.shiftRightInv as "TextII.shiftRightInv"
/-- 全単射の情報を取り出す。 -/
TheoremDoc TextII.shiftBijective as "TextII.shiftBijective"
/-- 逆写像との合成。 -/
TheoremDoc TextII.shiftInverse as "TextII.shiftInverse"
/-- 演習27.2(1)の具体例：全単射でも加法を保たない。 -/
TheoremDoc TextII.shiftNotAdd as "TextII.shiftNotAdd"
/-- 同じ全単射は順序を保つ。 -/
TheoremDoc TextII.shiftMonotone as "TextII.shiftMonotone"
/-- 順序の保存と反映。 -/
TheoremDoc TextII.shiftOrderIff as "TextII.shiftOrderIff"
/-- OrderIsoは順序の同値を持つ。 -/
TheoremDoc TextII.shiftOrderIsoApply as "TextII.shiftOrderIsoApply"
/-- 等号だけの関係は半順序。 -/
TheoremDoc TextII.eqOrderPartial as "TextII.eqOrderPartial"
/-- 二元の鎖の反射性。 -/
TheoremDoc TextII.chainOrderRefl as "TextII.chainOrderRefl"
/-- 二元の鎖の反対称性。 -/
TheoremDoc TextII.chainOrderAntisymm as "TextII.chainOrderAntisymm"
/-- 二元の鎖の推移性。 -/
TheoremDoc TextII.chainOrderTrans as "TextII.chainOrderTrans"
/-- 半順序の反例：正方向は順序を保つ。 -/
TheoremDoc TextII.idPreservesOrder as "TextII.idPreservesOrder"
/-- 半順序の反例：逆方向は順序を保たない。 -/
TheoremDoc TextII.idReverseNotPreserving as "TextII.idReverseNotPreserving"
/-- 全順序を定義域とする単射は順序を反映する。 -/
TheoremDoc TextII.reflectsOrder as "TextII.reflectsOrder"
/-- 全順序からの順序を保つ全単射の逆も順序を保つ。 -/
TheoremDoc TextII.inverseMonotone as "TextII.inverseMonotone"
/-- 部分型の元を構成する。 -/
TheoremDoc TextII.evenSix as "TextII.evenSix"
/-- 偶数の加法についての閉性。 -/
TheoremDoc TextII.evenAddClosed as "TextII.evenAddClosed"
/-- 整数から偶数全体への単射性。 -/
TheoremDoc TextII.evenDoubleInj as "TextII.evenDoubleInj"
/-- 整数から偶数全体への全射性。 -/
TheoremDoc TextII.evenDoubleSurj as "TextII.evenDoubleSurj"
/-- 例27.1：整数と偶数全体は同じ濃度。 -/
TheoremDoc TextII.evenDoubleBijective as "TextII.evenDoubleBijective"
/-- 例27.1：2倍する写像は加法を保つ。 -/
TheoremDoc TextII.evenDoubleAdd as "TextII.evenDoubleAdd"
/-- 演習27.2(3)：加法を保つ全単射の逆も加法を保つ。 -/
TheoremDoc TextII.inversePreservesAdd as "TextII.inversePreservesAdd"
/-- 偶数から整数への逆写像も加法を保つ。 -/
TheoremDoc TextII.evenInverseAdd as "TextII.evenInverseAdd"
/-- AddEquivから加法の保存を取り出す。 -/
TheoremDoc TextII.evenAddIsoMap as "TextII.evenAddIsoMap"
/-- 演習27.2(2)：2倍する写像は乗法を保たない。 -/
TheoremDoc TextII.doubleNotMul as "TextII.doubleNotMul"
/-- 1は偶数ではない。 -/
TheoremDoc TextII.oneNotEven as "TextII.oneNotEven"
/-- 乗法を保つ全射は1の像を左単位元に送る。 -/
TheoremDoc TextII.mulUnitImage as "TextII.mulUnitImage"
/-- 乗法を保つ全射は存在しない。 -/
TheoremDoc TextII.noMulSurj as "TextII.noMulSurj"
/-- 整数と偶数全体は乗法について同型でない。 -/
TheoremDoc TextII.noMultiplicativeBijection as "TextII.noMultiplicativeBijection"
/-- 正の自然数の最小元は1。 -/
TheoremDoc TextII.posOneLeast as "TextII.posOneLeast"
/-- 順序を保つ全射は最小元を最小元に送る。 -/
TheoremDoc TextII.monotoneImageLeast as "TextII.monotoneImageLeast"
/-- 演習27.2(4)：正の自然数から整数への順序保存全射はない。 -/
TheoremDoc TextII.noMonotoneSurj as "TextII.noMonotoneSurj"
/-- 自然数と整数は通常の順序について同型でない。 -/
TheoremDoc TextII.noOrderBijection as "TextII.noOrderBijection"
/-- 同じ濃度でも順序同型とは限らない。 -/
TheoremDoc TextII.sameSizeNotOrder as "TextII.sameSizeNotOrder"
/-- 加法同型関係の反射性。 -/
TheoremDoc TextII.addIsoRefl as "TextII.addIsoRefl"
/-- 加法同型関係の対称性。 -/
TheoremDoc TextII.addIsoSymm as "TextII.addIsoSymm"
/-- 加法同型関係の推移性。 -/
TheoremDoc TextII.addIsoTrans as "TextII.addIsoTrans"
/-- 総仕上げ：整数と偶数全体は加法同型。 -/
TheoremDoc TextII.intEvenAddIso as "TextII.intEvenAddIso"
/-- 恒等写像は加法同型。 -/
TheoremDoc AddEquiv.refl as "AddEquiv.refl"
