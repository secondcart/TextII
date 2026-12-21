import Game.Topics.CompositionQuotients

/-! 第16回：通常の Lean での別解。ゲーム本体では一行単位のタクティクを使う。 -/
set_option autoImplicit false

example {α β γ : Type*} (f : α → β) (g : β → γ)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := by
  intro a b hab
  apply hf
  apply hg
  exact hab

example : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3,
    ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  intro h
  rcases h with ⟨F, hF⟩
  apply TextII.q3ZeroNeFour
  calc
    TextII.qmod 3 0 = F (TextII.qmod 4 0) := (hF 0).symm
    _ = F (TextII.qmod 4 4) := congrArg F TextII.q4ZeroEqFour
    _ = TextII.qmod 3 4 := hF 4

example {α β : Type*} (s : Setoid α) (f : α → β)
    (h : ∀ a b : α, s.r a b → f a = f b) :
    ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  exact TextII.factorUnique s f h

namespace TextII.World16Supplement

-- 第10問。合成が全単射なら、中間の元をすべて通ることと、
-- 後の写像が中間の元を区別できることは同値です。
theorem middleIff {α β γ : Type*} (f : α → β) (g : β → γ)
    (h : Function.Bijective (g ∘ f)) :
    Function.Surjective f ↔ Function.Injective g := by
  constructor
  · intro hf b b' e
    rcases hf b with ⟨a, rfl⟩
    rcases hf b' with ⟨a', rfl⟩
    have haa : a = a' := h.1 e
    rw [haa]
  · intro hg b
    rcases h.2 (g b) with ⟨a, ha⟩
    exact ⟨a, hg ha⟩

-- 第14問。計算規則と、代表元によらないことを分けて使います。
example {α β : Type*} (s : Setoid α) (f : α → β)
    (h : ∀ a b, s.r a b → f a = f b) (a b : α) (hab : s.r a b) :
    TextII.descend s f h (TextII.projection s a) = f b := by
  rw [TextII.descendOnRep]
  exact h a b hab

-- 第26問。差が法の整数倍であるという定義なら、法が任意の整数でも示せます。
theorem sameRepresentativeIff (m n : ℤ) :
    (∃ F : TextII.Mod m → TextII.Mod n,
      ∀ a : ℤ, F (TextII.qmod m a) = TextII.qmod n a) ↔ n ∣ m := by
  constructor
  · rintro ⟨F, hF⟩
    have hm : TextII.qmod m m = TextII.qmod m 0 := by
      apply Quotient.sound
      exact ⟨1, by ring⟩
    have hn := congrArg F hm
    rw [hF m, hF 0] at hn
    have hdiff : TextII.modRel n m 0 := Quotient.exact hn
    rcases hdiff with ⟨k, hk⟩
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨d, hd⟩
    have respect : ∀ a b, (TextII.modSetoid m).r a b →
        TextII.qmod n a = TextII.qmod n b := by
      intro a b h
      rcases h with ⟨k, hk⟩
      apply Quotient.sound
      change TextII.modRel n a b
      refine ⟨d * k, ?_⟩
      rw [hk, hd, mul_assoc]
    refine ⟨TextII.descend (TextII.modSetoid m) (TextII.qmod n) respect, ?_⟩
    intro a
    rfl

-- 第34問。整数では平方が等しい二つの入力は、一致するか符号だけが違います。
def square (a : ℤ) := a ^ 2

theorem squareClass (a b : ℤ) :
    (TextII.fiberSetoid square).r b a ↔ b = a ∨ b = -a := by
  change b ^ 2 = a ^ 2 ↔ b = a ∨ b = -a
  constructor
  · intro h
    have hprod : (b - a) * (b + a) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h1 | h2
    · left
      omega
    · right
      omega
  · rintro (rfl | rfl) <;> ring

example (a : ℤ) :
    (TextII.quotientToRange square (TextII.projection (TextII.fiberSetoid square) a)).val =
      a ^ 2 := by
  rfl

example : Function.Bijective (TextII.quotientToRange square) :=
  TextII.quotientToRangeBijective square

-- 一般論と、整数の合同類に使った既存の定義の依存先を比較できます。
#print axioms TextII.factorUnique
#print axioms TextII.quotientToRangeBijective
#print axioms TextII.modSetoid

end TextII.World16Supplement
