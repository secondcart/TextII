import Game.Topics.Bijections
import Mathlib.Data.Set.Image

open Set

namespace TextII
set_option autoImplicit false

theorem imageIntro {α β : Type*} (f : α → β) (S : Set α) (x : α) (hx : x ∈ S) : f x ∈ f '' S := by
  change ∃ a ∈ S, f a = f x
  refine ⟨x, ?_, ?_⟩
  exact hx
  rfl

theorem preimageEqInverseImage {α β : Type*} (f : α → β) (g : β → α) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (T : Set β) : f ⁻¹' T = g '' T := by
  apply Set.ext
  intro x
  change f x ∈ T ↔ ∃ y ∈ T, g y = x
  constructor
  intro hx
  refine ⟨f x, hx, ?_⟩
  exact hl x
  intro h
  rcases h with ⟨y, hy, hgy⟩
  rw [← hgy, hr y]
  exact hy

theorem sqLeLower (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  by_contra hn
  have hlt : x < -r := lt_of_not_ge hn
  have h1 : 0 < -r - x := by linarith
  have h2 : 0 < r - x := by linarith
  have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2
  nlinarith only [h, hp]

theorem sqLeUpper (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  by_contra hn
  have hlt : r < x := lt_of_not_ge hn
  have h1 : 0 < x - r := by linarith
  have h2 : 0 < x + r := by linarith
  have hp : 0 < (x - r) * (x + r) := mul_pos h1 h2
  nlinarith only [h, hp]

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
  apply Set.ext
  intro y
  change (∃ x : ℝ, (-r ≤ x ∧ x ≤ s) ∧ x ^ 2 = y) ↔ (0 ≤ y ∧ y ≤ r ^ 2)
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
  have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]
  have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb
  refine ⟨-Real.sqrt y, ⟨hx.1, ?_⟩, ?_⟩
  linarith only [hroot, hs]
  nlinarith only [hsq]

theorem squareImageExample : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem squarePreimageExample : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  apply Set.ext
  intro x
  change (1 ≤ x ^ 2 ∧ x ^ 2 ≤ 4) ↔ (-2 ≤ x ∧ x ≤ -1) ∨ (1 ≤ x ∧ x ≤ 2)
  rw [TextII.oneLeSq x, TextII.sqLeTwo x]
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
  apply Set.ext
  intro x
  change (f x ∈ C ∨ f x ∈ D) ↔ (f x ∈ C ∨ f x ∈ D)
  rfl

theorem preimageInter {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  change (f x ∈ C ∧ f x ∈ D) ↔ (f x ∈ C ∧ f x ∈ D)
  rfl

theorem preimageCompl {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  apply Set.ext
  intro x
  change (¬ f x ∈ C) ↔ (¬ f x ∈ C)
  rfl

theorem preimageDiff {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  change (f x ∈ C ∧ f x ∉ D) ↔ (f x ∈ C ∧ f x ∉ D)
  rfl

theorem imageUnion {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  apply Set.ext
  intro y
  change (∃ x, (x ∈ S ∨ x ∈ T) ∧ f x = y) ↔ (∃ s ∈ S, f s = y) ∨ (∃ t ∈ T, f t = y)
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
  subst t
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
  have hy : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := ⟨TextII.squareImageMinusOne, TextII.squareImageOne⟩
  rw [← h] at hy
  rcases hy with ⟨x, hx, heq⟩
  have h1 : x = -1 := Set.mem_singleton_iff.mp hx.1
  have h2 : x = 1 := Set.mem_singleton_iff.mp hx.2
  linarith

theorem subsetPreimageImage {α β : Type*} (f : α → β) (S : Set α) : S ⊆ f ⁻¹' (f '' S) := by
  intro x hx
  change f x ∈ f '' S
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
  change f x ∈ f '' S at hx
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
  apply Set.ext
  intro x
  change (-1 ≤ x ^ 2 ∧ x ^ 2 ≤ 1) ↔ (-1 ≤ x ∧ x ≤ 1)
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
  change 0 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 1 at hx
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
  apply Set.ext
  intro y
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

/-- 写像 f と終域の部分集合 T から、f x が T に属するすべての入力 x を集める集合です。f ⁻¹' T と書きます。逆写像の存在は不要です。 -/
DefinitionDoc Set.preimage as "Set.preimage"
/-- 二つの因子が非負なら、その積も非負です。 -/
TheoremDoc mul_nonneg as "mul_nonneg"
/-- r が非負のとき、平方の上界から x が -r より小さくないことを示します。 因数分解して積の符号を調べる証明です。 -/
TheoremDoc TextII.sqLeLower as "TextII.sqLeLower"
/-- 前問と対になる上側の境界の証明です。 二つの境界がそろいました。 -/
TheoremDoc TextII.sqLeUpper as "TextII.sqLeUpper"
/-- 講座の補助定理 sqLeBound を、二つの境界を別々に示した後にまとめます。 平方の不等式を一次不等式に変換できます。 -/
TheoremDoc TextII.sqLeBound as "TextII.sqLeBound"
/-- 平方が r² 以上なら、入力は -r 以下か r 以上です。積の符号に帰着する点は前問と同じです。 平方の上界は区間、下界は二つの範囲を与えます。 -/
TheoremDoc TextII.boundLeSq as "TextII.boundLeSq"
/-- 例15.1で使う具体的な補助定理を準備します。 抽象的な定理を具体的な数値に適用します。 -/
TheoremDoc TextII.sqLeTwo as "TextII.sqLeTwo"
/-- 平方が1以上となる範囲を準備します。 次の逆像の計算で使います。 -/
TheoremDoc TextII.oneLeSq as "TextII.oneLeSq"
/-- 例15.1と演習15.5で同じ証明を使えるよう、0 ≤ s ≤ r の閉区間 [-r,s] の像を求めます。正の平方根は s を超える場合があるので、負の平方根を選びます。 選んだ証人が指定した区間に属することまで証明しました。 -/
TheoremDoc TextII.squareImageInterval as "TextII.squareImageInterval"
/-- 共通部分から出発すると、一つの入力が両方の集合に属します。 二つの像で同じ証人を再利用できることが包含の理由です。 -/
TheoremDoc TextII.imageInterSubset as "TextII.imageInterSubset"
/-- 例15.3の反例を作るための最初の所属証明です。 -1 は出力 1 を与えます。 -/
TheoremDoc TextII.squareImageMinusOne as "TextII.squareImageMinusOne"
/-- 例15.3の反例を作るための二番目の所属証明です。 異なる入力から同じ出力に到達しました。 -/
TheoremDoc TextII.squareImageOne as "TextII.squareImageOne"
/-- 入力 x が S に属するなら、出力 f x は S の像に属します。 証人、所属、出力の等号をそろえます。 -/
TheoremDoc TextII.imageIntro as "TextII.imageIntro"
/-- 像を取って逆像を取ると、元の入力は必ず含まれます。 像の逆像は元の集合より小さくなりません。 -/
TheoremDoc TextII.subsetPreimageImage as "TextII.subsetPreimageImage"
/-- 平方の非負性から下側の条件は自動的に成立します。 逆像は [-1,1] です。 -/
TheoremDoc TextII.squarePreimageUnit as "TextII.squarePreimageUnit"
/-- 例15.1で負の平方根を選んだ証明を再利用します。 逆像の像を求める準備ができました。 -/
TheoremDoc TextII.squareImageUnit as "TextII.squareImageUnit"
/-- 演習15.4とは操作の順序が反対です。今度は終域の部分集合から始めます。 逆像の像は元の集合より大きくなりません。 -/
TheoremDoc TextII.imagePreimageSubset as "TextII.imagePreimageSubset"
/-- 単射の場合は余計な入力が追加されません。 単射性が像の逆像の等号を保証します。 -/
TheoremDoc TextII.preimageImageOfInjective as "TextII.preimageImageOfInjective"
/-- 全射なら終域に到達できない元がないので、逆像の像で元の集合に戻れます。 像の逆像には単射性、逆像の像には全射性が関係します。 -/
TheoremDoc TextII.imagePreimageOfSurjective as "TextII.imagePreimageOfSurjective"
/-- 逆像を取ってから像を取ると、T のうち実際に値として現れる元だけが残ります。 全射の場合に等号が成立する理由も、この定理から説明できます。 -/
TheoremDoc TextII.imagePreimageEqInterRange as "TextII.imagePreimageEqInterRange"
/-- 演習15.4の解答にある逆方向です。すべての部分集合について等号が成立するという仮定を、一点集合に適用します。 集合の等号による単射性の特徴付けができました。 -/
TheoremDoc TextII.injectiveOfPreimageImage as "TextII.injectiveOfPreimageImage"
/-- 前回の両側の逆写像の条件を使います。逆像そのものは全単射性なしに定義できますが、逆写像があればその像と一致します。 同じ記号を使う理由を、二つの逆写像の条件から説明できました。 -/
TheoremDoc TextII.preimageEqInverseImage as "TextII.preimageEqInverseImage"
/-- 逆像では入力が最初から固定されています。単射性も全射性も仮定しません。 逆像は和集合と両立します。 -/
TheoremDoc TextII.preimageUnion as "TextII.preimageUnion"
/-- 逆像では入力が最初から固定されています。単射性も全射性も仮定しません。 逆像は共通部分と両立します。 -/
TheoremDoc TextII.preimageInter as "TextII.preimageInter"
/-- 左辺の補集合は終域、右辺の補集合は定義域を全体集合とします。 型によって全体集合が区別されます。 -/
TheoremDoc TextII.preimageCompl as "TextII.preimageCompl"
/-- 差集合についても逆像は等号を保ちます。 逆像と集合演算の対応を確認しました。 -/
TheoremDoc TextII.preimageDiff as "TextII.preimageDiff"
/-- 像の場合は存在量化と選言を組み替えます。逆像の場合と違い、定義を展開するだけでは終わりません。 任意の写像で和集合の像は像の和集合と一致します。 -/
TheoremDoc TextII.imageUnion as "TextII.imageUnion"
/-- 逆向きの包含では別々の入力が現れます。単射性により同じ入力だと示せます。 単射性が二つの証人を一つにまとめます。 -/
TheoremDoc TextII.imageInterOfInjective as "TextII.imageInterOfInjective"
/-- 平方写像で二つの異なる一点集合を考えます。右辺にだけ現れる具体的な値 1 を使います。 一般の写像では逆向きの包含が成立しないことを示しました。 -/
TheoremDoc TextII.imageInterCounterexample as "TextII.imageInterCounterexample"
/-- 平方写像で S を 1 だけの一点集合とします。1 と -1 は同じ値を取るため、像の逆像には -1 も含まれます。 像の逆像には元の集合になかった入力が追加されることがあります。 -/
TheoremDoc TextII.preimageImageCounterexample as "TextII.preimageImageCounterexample"
/-- 逆像は [-1,1] ですが、その像は [0,1] です。元の区間にある負の値が失われます。 逆像の像が真部分集合になる具体例を示しました。 -/
TheoremDoc TextII.imagePreimageCounterexample as "TextII.imagePreimageCounterexample"
/-- 例15.1の像を、前問の負の平方根を用いた一般定理から求めます。 像は閉区間 [0,4] です。 -/
TheoremDoc TextII.squareImageExample as "TextII.squareImageExample"
/-- 像と異なり新しい入力を選ばず、固定した入力の所属条件を変形します。 逆像は [-2,-1] と [1,2] の和集合です。 -/
TheoremDoc TextII.squarePreimageExample as "TextII.squarePreimageExample"
