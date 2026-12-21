import Game.Topics.Bijections
import Mathlib.Data.Set.Image

open Set

namespace TextII
set_option autoImplicit false

theorem imageIntro {α β : Type*} (f : α → β) (S : Set α) (x : α) (hx : x ∈ S) : f x ∈ f '' S := by
  refine ⟨x, ?_, ?_⟩
  exact hx
  rfl

theorem preimageEqInverseImage {α β : Type*} (f : α → β) (g : β → α) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (T : Set β) : f ⁻¹' T = g '' T := by
  ext x
  change f x ∈ T ↔ ∃ y ∈ T, g y = x
  constructor
  intro hx
  refine ⟨f x, hx, ?_⟩
  exact hl x
  intro h
  rcases h with ⟨y, hy, hgy⟩
  rw [← hgy, hr y]
  exact hy

theorem imageSubsetIff {α β : Type*} (f : α → β) (S : Set α) (T : Set β) : f '' S ⊆ T ↔ S ⊆ f ⁻¹' T := by
  constructor
  intro h x hx
  apply h
  exact ⟨x, hx, rfl⟩
  intro h y hy
  rcases hy with ⟨x, hx, heq⟩
  rw [← heq]
  exact h hx

theorem sqLeLower (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  by_contra hn
  have hlt : x < -r := lt_of_not_ge hn
  have h1 : 0 < -r - x := by linarith
  have h2 : 0 < r - x := by linarith
  have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2
  nlinarith only [h, hp]

theorem sqLeUpper (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  have hneg : (-x) ^ 2 ≤ r ^ 2 := by nlinarith only [h]
  have hl := TextII.sqLeLower (-x) r hr hneg
  linarith only [hl]

theorem sqLeBound (x r : ℝ) (hr : 0 ≤ r) : x ^ 2 ≤ r ^ 2 ↔ -r ≤ x ∧ x ≤ r := by
  constructor
  intro h
  constructor
  exact TextII.sqLeLower x r hr h
  exact TextII.sqLeUpper x r hr h
  intro h
  rcases h with ⟨hl, hu⟩
  have h1 : 0 ≤ x + r := by linarith
  have h2 : 0 ≤ r - x := by linarith
  have hp : 0 ≤ (x + r) * (r - x) := mul_nonneg h1 h2
  nlinarith only [hp]

theorem boundLeSq (x r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x := by
  constructor
  intro h
  by_cases hl : x ≤ -r
  exact Or.inl hl
  right
  by_contra hu
  have hl' : -r < x := lt_of_not_ge hl
  have hu' : x < r := lt_of_not_ge hu
  have h1 : 0 < x + r := by linarith
  have h2 : 0 < r - x := by linarith
  have hp : 0 < (x + r) * (r - x) := mul_pos h1 h2
  nlinarith only [h, hp]
  intro h
  rcases h with hl | hu
  have h1 : 0 ≤ -r - x := by linarith
  have h2 : 0 ≤ r - x := by linarith
  have hp : 0 ≤ (-r - x) * (r - x) := mul_nonneg h1 h2
  nlinarith only [hp]
  have h1 : 0 ≤ x - r := by linarith
  have h2 : 0 ≤ x + r := by linarith
  have hp : 0 ≤ (x - r) * (x + r) := mul_nonneg h1 h2
  nlinarith only [hp]

theorem squareImageSubset (r : ℝ) (hr : 0 ≤ r) : TextII.squareMap '' Set.Icc (-r) r ⊆ Set.Icc 0 (r ^ 2) := by
  rw [TextII.imageSubsetIff]
  intro x hx
  change 0 ≤ x ^ 2 ∧ x ^ 2 ≤ r ^ 2
  constructor
  exact sq_nonneg x
  exact (TextII.sqLeBound x r hr).mpr hx

theorem squarePreimageRay (r : ℝ) (hr : 0 ≤ r) : TextII.squareMap ⁻¹' Set.Ici (r ^ 2) = {x | x ≤ -r} ∪ Set.Ici r := by
  ext x
  change r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x
  exact TextII.boundLeSq x r hr

theorem sqLeTwo (x : ℝ) : x ^ 2 ≤ 4 ↔ -2 ≤ x ∧ x ≤ 2 := by
  have h := TextII.sqLeBound x 2 (by norm_num)
  norm_num at h
  exact h

theorem oneLeSq (x : ℝ) : 1 ≤ x ^ 2 ↔ x ≤ -1 ∨ 1 ≤ x := by
  have h := TextII.boundLeSq x 1 (by norm_num)
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hone] at h
  exact h

theorem squareImageInterval (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc, TextII.squareMap]
  constructor
  intro h
  rcases h with ⟨x, ⟨hl, hu⟩, heq⟩
  have hur : x ≤ r := by linarith
  have hb : x ^ 2 ≤ r ^ 2 := (TextII.sqLeBound x r hr).mpr ⟨hl, hur⟩
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  constructor
  nlinarith only [hn, heq]
  nlinarith only [hb, heq]
  intro h
  rcases h with ⟨hy0, hyr⟩
  refine ⟨-Real.sqrt y, ?_, ?_⟩
  have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]
  have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb
  refine ⟨hx.1, ?_⟩
  linarith only [hroot, hs]
  nlinarith only [Real.sq_sqrt hy0]

theorem squareImageExample : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem squarePreimageExample : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_union, TextII.squareMap]
  have lower := TextII.boundLeSq x 1 (by norm_num)
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hone] at lower
  have upper := TextII.sqLeBound x 2 (by norm_num)
  norm_num at upper
  rw [lower, upper]
  constructor
  intro h
  rcases h with ⟨h, hl, hu⟩
  rcases h with hn | hp
  exact Or.inl ⟨hl, hn⟩
  exact Or.inr ⟨hp, hu⟩
  intro h
  rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
  refine ⟨Or.inl hu, hl, ?_⟩
  linarith
  refine ⟨Or.inr hl, ?_, hu⟩
  linarith

theorem preimageUnion {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D) := by
  ext x
  rfl

theorem preimageInter {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  ext x
  rfl

theorem preimageCompl {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  ext x
  rfl

theorem preimageDiff {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  ext x
  rfl

theorem imageUnion {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  ext y
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  rcases hx with hs | ht
  left
  exact ⟨x, hs, heq⟩
  right
  exact ⟨x, ht, heq⟩
  intro h
  rcases h with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩
  exact ⟨s, Or.inl hs, heq⟩
  exact ⟨t, Or.inr ht, heq⟩

theorem imageInterSubset {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∩ T) ⊆ f '' S ∩ f '' T := by
  intro y hy
  rcases hy with ⟨x, hx, heq⟩
  constructor
  exact ⟨x, hx.1, heq⟩
  exact ⟨x, hx.2, heq⟩

theorem imageInterOfInjective {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Set.Subset.antisymm
  exact TextII.imageInterSubset f S T
  intro y hy
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  have heq : f s = f t := hsy.trans hty.symm
  have hst : s = t := hf heq
  rw [← hst] at ht
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

theorem squareImageMinusOne : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) := by
  refine ⟨-1, ?_, ?_⟩
  rfl
  change (-1 : ℝ) ^ 2 = 1
  norm_num

theorem squareImageOne : (1 : ℝ) ∈ TextII.squareMap '' ({1} : Set ℝ) := by
  refine ⟨1, ?_, ?_⟩
  rfl
  change (1 : ℝ) ^ 2 = 1
  norm_num

theorem imageInterCounterexample : TextII.squareMap '' (({-1} : Set ℝ) ∩ {1}) ≠ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := by
  intro h
  have hy := And.intro TextII.squareImageMinusOne TextII.squareImageOne
  rw [← Set.mem_inter_iff] at hy
  rw [← h] at hy
  rcases hy with ⟨x, hx, heq⟩
  have h1 : x = -1 := Set.mem_singleton_iff.mp hx.1
  have h2 : x = 1 := Set.mem_singleton_iff.mp hx.2
  linarith

theorem subsetPreimageImage {α β : Type*} (f : α → β) (S : Set α) : S ⊆ f ⁻¹' (f '' S) := by
  intro x hx
  exact TextII.imageIntro f S x hx

theorem preimageImageCounterexample : TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) ≠ ({1} : Set ℝ) := by
  intro h
  have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩
  rw [h] at hx
  have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp hx
  norm_num at hbad

theorem preimageImageOfInjective {α β : Type*} (f : α → β) (hf : Function.Injective f) (S : Set α) : f ⁻¹' (f '' S) = S := by
  apply Set.Subset.antisymm
  intro x hx
  rcases hx with ⟨s, hs, heq⟩
  have he : s = x := hf heq
  rw [← he]
  exact hs
  exact TextII.subsetPreimageImage f S

theorem injectiveOfPreimageImage {α β : Type*} (f : α → β) (h : ∀ S : Set α, f ⁻¹' (f '' S) = S) : Function.Injective f := by
  intro a b hab
  have hb : b ∈ f ⁻¹' (f '' ({a} : Set α)) := ⟨a, rfl, hab⟩
  rw [h {a}] at hb
  exact (Set.mem_singleton_iff.mp hb).symm

theorem imagePreimageSubset {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  intro y hy
  rcases hy with ⟨x, hx, heq⟩
  change f x ∈ T at hx
  rw [heq] at hx
  exact hx

theorem squarePreimageUnit : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc, TextII.squareMap]
  have hb := TextII.sqLeBound x 1 (by norm_num)
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hone] at hb
  constructor
  intro h
  exact hb.mp h.2
  intro h
  constructor
  linarith [sq_nonneg x]
  exact hb.mpr h

theorem squareImageUnit : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1 := by
  have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem imagePreimageCounterexample : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1 := by
  rw [TextII.squarePreimageUnit, TextII.squareImageUnit]
  intro h
  have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← h] at hx
  linarith only [hx.1]

theorem imagePreimageOfSurjective {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  apply Set.Subset.antisymm
  exact TextII.imagePreimageSubset f T
  intro y hy
  rcases hf y with ⟨x, heq⟩
  refine ⟨x, ?_, heq⟩
  change f x ∈ T
  rw [heq]
  exact hy

theorem imagePreimageEqInterRange {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) = T ∩ Set.range f := by
  ext y
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  constructor
  change f x ∈ T at hx
  rw [← heq]
  exact hx
  exact ⟨x, heq⟩
  intro h
  rcases h with ⟨hy, ⟨x, heq⟩⟩
  refine ⟨x, ?_, heq⟩
  change f x ∈ T
  rw [heq]
  exact hy

end TextII

/--
`Set.preimage f T = {x | f x ∈ T}`

`f ⁻¹' T` は出力が T に入る入力を集めます。`hx : x ∈ f ⁻¹' T` なら `change f x ∈ T at hx` と書けます。f が逆写像を持つ必要はありません。
-/
DefinitionDoc Set.preimage as "Set.preimage"

/--
`TextII.imageIntro f S x : x ∈ S → f x ∈ f '' S`

入力の所属 `hx : x ∈ S` から `TextII.imageIntro f S x hx` で像への所属を得ます。証人は x で、出力の等式は `rfl` です。
-/
TheoremDoc TextII.imageIntro as "TextII.imageIntro"

/--
`TextII.preimageEqInverseImage f g hl hr T : f ⁻¹' T = g '' T`

`hl : Function.LeftInverse g f` と `hr : Function.RightInverse g f` の両方があれば、`rw [TextII.preimageEqInverseImage f g hl hr T]` で逆像を逆写像による像に直せます。
-/
TheoremDoc TextII.preimageEqInverseImage as "TextII.preimageEqInverseImage"

/--
`TextII.imageSubsetIff f S T : f '' S ⊆ T ↔ S ⊆ f ⁻¹' T`

どちらも S の各元を写すと T に入るという条件です。`rw [TextII.imageSubsetIff]` で像に対する包含を、入力を一つずつ調べる問題に変えられます。
-/
TheoremDoc TextII.imageSubsetIff as "TextII.imageSubsetIff"

/--
`TextII.sqLeLower x r : 0 ≤ r → x ^ 2 ≤ r ^ 2 → -r ≤ x`

`hr : 0 ≤ r` と `h : x ^ 2 ≤ r ^ 2` があるとき、`TextII.sqLeLower x r hr h` は区間の左端の条件を与えます。背理法で左端より外の点を除きます。
-/
TheoremDoc TextII.sqLeLower as "TextII.sqLeLower"

/--
`TextII.sqLeUpper x r : 0 ≤ r → x ^ 2 ≤ r ^ 2 → x ≤ r`

`hr : 0 ≤ r` と `h : x ^ 2 ≤ r ^ 2` から、`TextII.sqLeUpper x r hr h` で右端の条件を得ます。符号を反転しても平方は変わらないことを使います。
-/
TheoremDoc TextII.sqLeUpper as "TextII.sqLeUpper"

/--
`TextII.sqLeBound x r : 0 ≤ r → (x ^ 2 ≤ r ^ 2 ↔ -r ≤ x ∧ x ≤ r)`

`hr : 0 ≤ r` のとき、`(TextII.sqLeBound x r hr).mp h` は平方の上界 h から両端の条件を取り出します。`.mpr` は区間に入ることから平方の上界を示します。
-/
TheoremDoc TextII.sqLeBound as "TextII.sqLeBound"

/--
`TextII.boundLeSq x r : 0 ≤ r → (r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x)`

`hr : 0 ≤ r` とします。`(TextII.boundLeSq x r hr).mp h` は平方の下界 h を二つの範囲の選言に変えます。`.mpr` にはどちらか一方の証明を渡します。
-/
TheoremDoc TextII.boundLeSq as "TextII.boundLeSq"

/--
`TextII.squareImageSubset r hr : TextII.squareMap '' Set.Icc (-r) r ⊆ Set.Icc 0 (r ^ 2)`

`hr : 0 ≤ r` とし、`hy` が左辺への所属を表すとき、`TextII.squareImageSubset r hr hy` で y の上下の境界を得ます。これだけでは区間の全点に届くことまでは分かりません。
-/
TheoremDoc TextII.squareImageSubset as "TextII.squareImageSubset"

/--
`TextII.squarePreimageRay r hr : TextII.squareMap ⁻¹' Set.Ici (r ^ 2) = {x | x ≤ -r} ∪ Set.Ici r`

`hr : 0 ≤ r` とします。`rw [TextII.squarePreimageRay r hr]` で半直線 [r², ∞) の逆像を二つの半直線の和集合として扱えます。
-/
TheoremDoc TextII.squarePreimageRay as "TextII.squarePreimageRay"

/--
`TextII.sqLeTwo x : x ^ 2 ≤ 4 ↔ -2 ≤ x ∧ x ≤ 2`

`(TextII.sqLeTwo x).mp h` で `h : x ^ 2 ≤ 4` を区間 [−2, 2] の条件に変えます。`.mpr` は逆向きです。
-/
TheoremDoc TextII.sqLeTwo as "TextII.sqLeTwo"

/--
`TextII.oneLeSq x : 1 ≤ x ^ 2 ↔ x ≤ -1 ∨ 1 ≤ x`

`rw [TextII.oneLeSq x]` で平方の下界を選言に直します。`rcases` で負の側と正の側に分けられます。
-/
TheoremDoc TextII.oneLeSq as "TextII.oneLeSq"

/--
`TextII.squareImageInterval r s hr hs hsr : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2)`

`hr : 0 ≤ r`、`hs : 0 ≤ s`、`hsr : s ≤ r` を渡します。`rw [TextII.squareImageInterval r s hr hs hsr]` で、原点から左側へ少なくとも同じ長さだけ延びる区間の像を求めます。
-/
TheoremDoc TextII.squareImageInterval as "TextII.squareImageInterval"

/--
`TextII.squareImageExample : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4`

`rw [TextII.squareImageExample]` で [−2, 1] の像を [0, 4] に置き換えます。出力が 1 を超えるときも、負の側に入力があります。
-/
TheoremDoc TextII.squareImageExample as "TextII.squareImageExample"

/--
`TextII.squarePreimageExample : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2`

`rw [TextII.squarePreimageExample]` で `1 ≤ x ^ 2 ∧ x ^ 2 ≤ 4` を満たす点を二つの閉区間に分けられます。
-/
TheoremDoc TextII.squarePreimageExample as "TextII.squarePreimageExample"

/--
`TextII.preimageUnion f C D : f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D)`

`rw [TextII.preimageUnion]` で逆像を和集合に分配します。所属するには `f x ∈ C` と `f x ∈ D` の少なくとも一方が成り立てば十分です。
-/
TheoremDoc TextII.preimageUnion as "TextII.preimageUnion"

/--
`TextII.preimageInter f C D : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D)`

`rw [TextII.preimageInter]` で共通部分の逆像を二つの逆像の共通部分にします。所属の証明は `constructor` で同じ出力についての二条件に分けられます。
-/
TheoremDoc TextII.preimageInter as "TextII.preimageInter"

/--
`TextII.preimageCompl f C : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ`

`rw [TextII.preimageCompl]` で補集合を取る順序を交換します。両辺の所属条件は `f x ∉ C` です。
-/
TheoremDoc TextII.preimageCompl as "TextII.preimageCompl"

/--
`TextII.preimageDiff f C D : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D)`

`rw [TextII.preimageDiff]` で差集合の逆像を扱います。入力 x が残る条件は `f x ∈ C ∧ f x ∉ D` です。
-/
TheoremDoc TextII.preimageDiff as "TextII.preimageDiff"

/--
`TextII.imageUnion f S T : f '' (S ∪ T) = f '' S ∪ f '' T`

`rw [TextII.imageUnion]` で和集合を写す順序を変えられます。片方の像の証人が、そのまま和集合の像の証人になります。
-/
TheoremDoc TextII.imageUnion as "TextII.imageUnion"

/--
`TextII.imageInterSubset f S T : f '' (S ∩ T) ⊆ f '' S ∩ f '' T`

`hy : y ∈ f '' (S ∩ T)` に `TextII.imageInterSubset f S T hy` を使うと、両方の像への所属を得ます。逆向きには二つの証人が違う可能性があります。
-/
TheoremDoc TextII.imageInterSubset as "TextII.imageInterSubset"

/--
`TextII.imageInterOfInjective f hf S T : f '' (S ∩ T) = f '' S ∩ f '' T`

`hf : Function.Injective f` により同じ出力を与える二つの入力が一致します。`rw [TextII.imageInterOfInjective f hf]` で共通部分の像を分解できます。
-/
TheoremDoc TextII.imageInterOfInjective as "TextII.imageInterOfInjective"

/--
`TextII.squareImageMinusOne : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ)`

`exact TextII.squareImageMinusOne` は −1 を入力として、出力 1 が負の一点集合の像に入ることを示します。
-/
TheoremDoc TextII.squareImageMinusOne as "TextII.squareImageMinusOne"

/--
`TextII.squareImageOne : (1 : ℝ) ∈ TextII.squareMap '' ({1} : Set ℝ)`

`exact TextII.squareImageOne` で、正の入力 1 からも同じ出力 1 が得られることを使えます。
-/
TheoremDoc TextII.squareImageOne as "TextII.squareImageOne"

/--
`TextII.imageInterCounterexample : TextII.squareMap '' (({-1} : Set ℝ) ∩ {1}) ≠ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ)`

元の二集合は交わりませんが、両方の像に 1 が入ります。等号を仮定した `h` に `TextII.imageInterCounterexample h` を使うと矛盾します。
-/
TheoremDoc TextII.imageInterCounterexample as "TextII.imageInterCounterexample"

/--
`TextII.subsetPreimageImage f S : S ⊆ f ⁻¹' (f '' S)`

`hx : x ∈ S` なら `TextII.subsetPreimageImage f S hx` で往復後にも x が残ると分かります。単射性は仮定しません。
-/
TheoremDoc TextII.subsetPreimageImage as "TextII.subsetPreimageImage"

/--
`TextII.preimageImageCounterexample : TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) ≠ ({1} : Set ℝ)`

同じ平方をもつ別の入力が逆像に追加されます。等号の仮定 `h` から `TextII.preimageImageCounterexample h` で矛盾を得ます。
-/
TheoremDoc TextII.preimageImageCounterexample as "TextII.preimageImageCounterexample"

/--
`TextII.preimageImageOfInjective f hf S : f ⁻¹' (f '' S) = S`

`hf : Function.Injective f` があるとき、`rw [TextII.preimageImageOfInjective f hf]` で像の逆像を S に戻せます。
-/
TheoremDoc TextII.preimageImageOfInjective as "TextII.preimageImageOfInjective"

/--
`TextII.injectiveOfPreimageImage f h : Function.Injective f`

`h : ∀ S : Set α, f ⁻¹' (f '' S) = S` を渡します。`TextII.injectiveOfPreimageImage f h hab` は `hab : f a = f b` から `a = b` を導きます。
-/
TheoremDoc TextII.injectiveOfPreimageImage as "TextII.injectiveOfPreimageImage"

/--
`TextII.imagePreimageSubset f T : f '' (f ⁻¹' T) ⊆ T`

`hy : y ∈ f '' (f ⁻¹' T)` なら `TextII.imagePreimageSubset f T hy` から `y ∈ T` が分かります。すべての写像で成り立ちます。
-/
TheoremDoc TextII.imagePreimageSubset as "TextII.imagePreimageSubset"

/--
`TextII.squarePreimageUnit : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1`

`rw [TextII.squarePreimageUnit]` で [−1, 1] の逆像を簡約できます。二乗が非負なので、上端 1 だけが入力を制限します。
-/
TheoremDoc TextII.squarePreimageUnit as "TextII.squarePreimageUnit"

/--
`TextII.squareImageUnit : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1`

`rw [TextII.squareImageUnit]` で [−1, 1] の像を [0, 1] として計算できます。負の値は像に入りません。
-/
TheoremDoc TextII.squareImageUnit as "TextII.squareImageUnit"

/--
`TextII.imagePreimageCounterexample : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1`

平方写像で逆像を写し直すと、元の区間の一部が失われます。等号の仮定 `h` は `TextII.imagePreimageCounterexample h` と矛盾します。
-/
TheoremDoc TextII.imagePreimageCounterexample as "TextII.imagePreimageCounterexample"

/--
`TextII.imagePreimageOfSurjective f hf T : f '' (f ⁻¹' T) = T`

`hf : Function.Surjective f` があれば、`rw [TextII.imagePreimageOfSurjective f hf]` で逆像の像を T に戻せます。
-/
TheoremDoc TextII.imagePreimageOfSurjective as "TextII.imagePreimageOfSurjective"

/--
`TextII.imagePreimageEqInterRange f T : f '' (f ⁻¹' T) = T ∩ Set.range f`

`rw [TextII.imagePreimageEqInterRange]` で往復後に残る部分を T と値域の共通部分に直せます。全射性が分からないときにも使えます。
-/
TheoremDoc TextII.imagePreimageEqInterRange as "TextII.imagePreimageEqInterRange"
