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
