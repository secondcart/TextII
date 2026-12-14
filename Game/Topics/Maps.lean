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
  change f a = f a
  rfl
  intro b hb
  change f a = b at hb
  exact hb.symm

theorem finiteMapCard (m n : ℕ) : Fintype.card (Fin m → Fin n) = n ^ m := by
  simp only [Fintype.card_fun, Fintype.card_fin]

theorem squareRange : Set.range TextII.squareMap = Set.Ici (0 : ℝ) := by
  apply Set.ext
  intro y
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
  apply Set.ext
  intro y
  change (∃ x : {x : α // x ∈ S}, f x.val = y) ↔ (∃ x ∈ S, f x = y)
  constructor
  intro h
  rcases h with ⟨x, hx⟩
  exact ⟨x.val, x.property, hx⟩
  intro h
  rcases h with ⟨x, hxS, hx⟩
  exact ⟨⟨x, hxS⟩, hx⟩

theorem mapCompAssoc {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  funext x
  change h (g (f x)) = h (g (f x))
  rfl

theorem mapIdComp {α β : Type*} (f : α → β) : id ∘ f = f := by
  funext x
  rfl

theorem mapCompId {α β : Type*} (f : α → β) : f ∘ id = f := by
  funext x
  rfl

theorem shiftedRange : Set.range TextII.shiftedSquare = Set.Ici (-1 : ℝ) := by
  apply Set.ext
  intro y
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
  apply Set.ext
  intro y
  change (∃ x : TextII.NonnegReal, x.val ^ 2 - 1 = y) ↔ -1 ≤ y
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val
  linarith
  intro hy
  have hnonneg : 0 ≤ y + 1 := by linarith
  refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩
  change (Real.sqrt (y + 1)) ^ 2 - 1 = y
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
  have hv := congrArg (fun k : ℝ → ℝ => k 0) h
  change 2 * (0 : ℝ) + 1 = 2 * (0 + 1) at hv
  norm_num at hv

end TextII

/-- 写像の等号を任意の入力に対する値の等号に帰着します。`funext x`。 -/
TacticDoc funext
/-- 平方写像の値で用いる定義。写像の型には定義域と終域が含まれます。squareMap は実数から実数への写像で、入力 x に x² を対応させます。 -/
DefinitionDoc TextII.squareMap as "TextII.squareMap"
/-- 写像のグラフの所属条件で用いる定義。graphOf f は第一成分 a と第二成分 f a が対応する順序対の集合です。第10ワールドの二項関係の具体例です。 -/
DefinitionDoc TextII.graphOf as "TextII.graphOf"
/-- 有限型の要素数で用いる定義。Fin n は0から n−1 までの n 個の元を持つ型です。Finset は有限集合を表し、Fintype は型全体が有限であることを表す仕組みです。 -/
DefinitionDoc Fintype.card as "Fintype.card"
/-- 有限型の要素数で用いる定理。Fin n は0から n−1 までの n 個の元を持つ型です。Finset は有限集合を表し、Fintype は型全体が有限であることを表す仕組みです。 -/
TheoremDoc Fintype.card_fin as "Fintype.card_fin"
/-- 有限型の要素数で用いる定理。Fin n は0から n−1 までの n 個の元を持つ型です。Finset は有限集合を表し、Fintype は型全体が有限であることを表す仕組みです。 -/
TheoremDoc TextII.graphUnique as "TextII.graphUnique"
/-- 有限型間の写像の個数で用いる定理。入力 m 個それぞれに n 個の出力を独立に選べるので、写像は n^m 個です。今回は既存定理を使います。 -/
TheoremDoc Fintype.card_fun as "Fintype.card_fun"
/-- 二元集合間の写像は四つで用いる定理。二つの入力の出力はそれぞれ0または1です。組合せは (0,0)、(0,1)、(1,0)、(1,1) の四つです。 -/
TheoremDoc TextII.finiteMapCard as "TextII.finiteMapCard"
/-- 無限列を写像として表すで用いる定義。無限列は自然数から値の型への写像です。Leanの添字は0始まりです。alternating は偶数番目に0、奇数番目に1を返します。 -/
DefinitionDoc TextII.alternating as "TextII.alternating"
/-- 有限列を写像として表すで用いる定義。triple : Fin 3 → ℕ は列 (10,11,12) です。添字1は第二項を指します。 -/
DefinitionDoc TextII.triple as "TextII.triple"
/-- 像への所属を存在量化で読むで用いる定義。終域は型 β 全体ですが、像は実際に値として現れる元の集合です。 -/
DefinitionDoc Set.range as "Set.range"
/-- 平方写像の像は非負の実数全体で用いる定理。平方写像の終域は実数全体ですが、像は非負の実数全体です。二方向の包含に対応する証明をします。 -/
TheoremDoc Real.sq_sqrt as "Real.sq_sqrt"
/-- 終域を非負実数に変更するで用いる定義。squareToNonneg の終域 NonnegReal は非負性の証明を持つ部分型です。squareMap の終域は ℝ です。型が異なるので二つの写像をそのまま等号で比較できません。 -/
DefinitionDoc TextII.NonnegReal as "TextII.NonnegReal"
/-- 終域を非負実数に変更するで用いる定義。squareToNonneg の終域 NonnegReal は非負性の証明を持つ部分型です。squareMap の終域は ℝ です。型が異なるので二つの写像をそのまま等号で比較できません。 -/
DefinitionDoc TextII.squareToNonneg as "TextII.squareToNonneg"
/-- 終域を非負実数に変更するで用いる定理。squareToNonneg の終域 NonnegReal は非負性の証明を持つ部分型です。squareMap の終域は ℝ です。型が異なるので二つの写像をそのまま等号で比較できません。 -/
TheoremDoc TextII.squareRange as "TextII.squareRange"
/-- 式が異なっても等しい写像で用いる定理。実数の絶対値と平方の平方根は同じ値を返します。外延性により二つの写像の等号を示します。 -/
TheoremDoc Real.sqrt_sq_eq_abs as "Real.sqrt_sq_eq_abs"
/-- 部分型による写像の制限で用いる定義。制限は定義域を S の元からなる部分型に変更し、終域を維持します。x.val は元の型の値、x.property は所属証明です。 -/
DefinitionDoc TextII.restrictTo as "TextII.restrictTo"
/-- 部分集合の像の所属条件で用いる定義。range は定義域全体の像、image は部分集合の像です。 -/
DefinitionDoc Set.image as "Set.image"
/-- 写像の合成の定義で用いる定理。g ∘ f は f を先に作用させ、その出力に g を作用させます。f の終域と g の定義域が一致しています。 -/
TheoremDoc TextII.rangeRestrict as "TextII.rangeRestrict"
/-- 足してから二乗するで用いる定義。addOne は実数に1を足す写像です。まず1を足し、次に平方を取ります。 -/
DefinitionDoc TextII.addOne as "TextII.addOne"
/-- 恒等写像との合成：左で用いる定理。終域の恒等写像を f の後に作用させます。 -/
TheoremDoc TextII.mapCompAssoc as "TextII.mapCompAssoc"
/-- 恒等写像との合成：右で用いる定理。定義域の恒等写像を f の前に作用させます。 -/
TheoremDoc TextII.mapIdComp as "TextII.mapIdComp"
/-- 演習13.5-A：元の写像の像で用いる定義。f(x)=x²−1 の像を求めます。平方の非負性と、y+1 の平方根を証人に選ぶことが核心です。 -/
DefinitionDoc TextII.shiftedSquare as "TextII.shiftedSquare"
/-- 演習13.5-A：元の写像の像で用いる定理。f(x)=x²−1 の像を求めます。平方の非負性と、y+1 の平方根を証人に選ぶことが核心です。 -/
TheoremDoc TextII.mapCompId as "TextII.mapCompId"
/-- 演習13.5-B：制限した写像の像で用いる定義。定義域を非負実数に制限しても終域は実数です。内側の山括弧は部分型、外側は存在命題の証明を作ります。 -/
DefinitionDoc TextII.shiftedRestricted as "TextII.shiftedRestricted"
/-- 演習13.5-B：制限した写像の像で用いる定理。定義域を非負実数に制限しても終域は実数です。内側の山括弧は部分型、外側は存在命題の証明を作ります。 -/
TheoremDoc Real.sqrt_nonneg as "Real.sqrt_nonneg"
/-- 演習13.5-B：制限した写像の像で用いる定理。定義域を非負実数に制限しても終域は実数です。内側の山括弧は部分型、外側は存在命題の証明を作ります。 -/
TheoremDoc TextII.shiftedRange as "TextII.shiftedRange"
/-- 演習13.5-C：異なる入力が同じ値を取るで用いる定理。異なる二つの実数が同じ値を取る例を構成します。 -/
TheoremDoc TextII.shiftedRestrictedRange as "TextII.shiftedRestrictedRange"
/-- 演習13.5-D：制限後は値の一致から入力の一致で用いる定理。一般には平方の等号から元の等号は従いません。ここでは入力が非負であることを使います。 -/
TheoremDoc Real.sqrt_sq as "Real.sqrt_sq"
/-- 演習13.5-D：制限後は値の一致から入力の一致で用いる定理。一般には平方の等号から元の等号は従いません。ここでは入力が非負であることを使います。 -/
TheoremDoc TextII.shiftedCollision as "TextII.shiftedCollision"
/-- 演習13.6-A：二倍してから足すで用いる定義。f(x)=2x、g(x)=x+1 とします。まず f、次に g を適用します。 -/
DefinitionDoc TextII.doubleMap as "TextII.doubleMap"
/-- 演習13.6-A：二倍してから足すで用いる定理。f(x)=2x、g(x)=x+1 とします。まず f、次に g を適用します。 -/
TheoremDoc TextII.restrictedNoCollision as "TextII.restrictedNoCollision"
/-- 演習13.6-B：足してから二倍するで用いる定理。今度は g、次に f を作用させます。 -/
TheoremDoc TextII.addAfterDouble as "TextII.addAfterDouble"
/-- 演習13.6-C：二つの合成写像は異なるで用いる定理。全ての入力で一致することと、一つの反例があることを使い分けます。 -/
TheoremDoc TextII.doubleAfterAdd as "TextII.doubleAfterAdd"
/-- 演習13.6-C：二つの合成写像は異なるで用いる定理。全ての入力で一致することと、一つの反例があることを使い分けます。 -/
TheoremDoc TextII.differentCompositions as "TextII.differentCompositions"
