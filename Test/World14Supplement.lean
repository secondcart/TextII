import Game.Topics.Bijections
import Mathlib.Logic.Equiv.Defs

namespace TextII.World14Supplement

-- 第16・21問。ゲームで一手ずつ書き換えた等式を calc でつなぐ別証明です。
example {α β : Type*} {f : α → β} {g : β → α}
    (hl : Function.LeftInverse g f) : Function.Injective f := by
  intro a b hab
  calc
    a = g (f a) := (hl a).symm
    _ = g (f b) := congrArg g hab
    _ = b := hl b

example {α β : Type*} (f : α → β) (g h : β → α)
    (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h := by
  calc
    g = g ∘ id := by rfl
    _ = g ∘ (f ∘ h) := by rw [hh]
    _ = (g ∘ f) ∘ h := by rfl
    _ = id ∘ h := by rw [hg]
    _ = h := by rfl

-- Equiv は写像・逆写像・両側の証明をまとめた構造。
noncomputable def affineEquiv : ℝ ≃ ℝ where
  toFun := TextII.affine
  invFun := TextII.affineInv
  left_inv := TextII.leftFromComp TextII.affineLeft
  right_inv := TextII.rightFromComp TextII.affineRight

-- 非負実数上の平方根を具体的な逆写像として確認する。
noncomputable def sqrtOnNonneg (y : TextII.NonnegReal) : TextII.NonnegReal :=
  ⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩

example : sqrtOnNonneg ∘ TextII.squareOnNonneg = id := by
  funext x
  apply Subtype.ext
  change Real.sqrt (x.val ^ 2) = x.val
  exact Real.sqrt_sq x.property

example : TextII.squareOnNonneg ∘ sqrtOnNonneg = id := by
  funext y
  apply Subtype.ext
  change (Real.sqrt y.val) ^ 2 = y.val
  exact Real.sq_sqrt y.property

-- 第10問。Fin 3 の三つの入力を Fin 2 の別々の値に送ることはできません。
example (f : Fin 3 → Fin 2) : ¬ Function.Injective f := by
  intro hi
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin] at h
  omega

-- 添字を 0 から数え、a と b を false と true で表します。
def ontoTwo (i : Fin 3) : Bool := decide (i = 2)

example : Function.Surjective ontoTwo := by
  intro b
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

-- 第15問。選んだ値を計算せず、どの右逆写像も左逆になれないことを示します。
theorem ontoUnit : Function.Surjective TextII.twoToOne := by
  intro u
  cases u
  exact ⟨false, rfl⟩

example : Function.RightInverse (TextII.inverseOfSurj TextII.twoToOne ontoUnit)
    TextII.twoToOne := TextII.inverseRight TextII.twoToOne ontoUnit

example (g : Unit → Bool) : ¬ Function.LeftInverse g TextII.twoToOne := by
  intro hl
  have h : false = true := TextII.injectiveOfLeft hl rfl
  cases h

-- 第25問。整数を 2 倍したときの像と、実数を 2 倍したときの全単射性。
example : Set.range TextII.doubleInt = {y : ℤ | Even y} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, two_mul x⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (two_mul x).trans hx.symm⟩

example : Function.Bijective (fun x : ℝ => 2 * x) := by
  constructor
  · intro a b hab
    change 2 * a = 2 * b at hab
    linarith
  · intro y
    refine ⟨y / 2, ?_⟩
    change 2 * (y / 2) = y
    ring

-- 第31問。ゲームで直接扱わなかった、定義域だけを狭める場合です。
noncomputable def squareToReal (x : TextII.NonnegReal) : ℝ := x.val ^ 2

example : Function.Injective squareToReal := by
  intro a b hab
  apply TextII.squareOnNonnegInjective
  apply Subtype.ext
  exact hab

example : ¬ Function.Surjective squareToReal := by
  intro hs
  rcases hs (-1) with ⟨x, hx⟩
  change x.val ^ 2 = -1 at hx
  linarith [sq_nonneg x.val]

-- 第20・32問。証明が参照する公理は、利用したライブラリの定理の分も含みます。
-- 原像を選択した具体的な箇所は inverseOfSurj の定義を開くと確認できます。
#print TextII.inverseOfSurj
#print axioms TextII.inverseRight
#print axioms TextII.bijectiveIffInverse

end TextII.World14Supplement
