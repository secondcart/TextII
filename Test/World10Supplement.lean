import Game.Topics.Relations

/-! 通常の Lean で試す補助教材。calc はゲームの Typewriter では使用しない。 -/

example {α : Type*} : TextII.RelSymm (fun a b : α => a = b) := by
  intro a b hab
  exact hab.symm

example {α : Type*} : TextII.RelTrans (fun a b : α => a = b) := by
  intro a b c hab hbc
  calc
    a = b := hab
    _ = c := hbc

example : TextII.RelTrans TextII.dvdRel := by
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  refine ⟨k * l, ?_⟩
  calc
    c = b * l := hl
    _ = (a * k) * l := by rw [hk]
    _ = a * (k * l) := by ring

-- 型クラスで同じ性質を表す。最初に constructor でクラスのフィールドを取り出す。
example : Std.Refl (fun a b : ℕ => a ≤ b) := by
  constructor
  intro a
  exact le_refl a

example : Std.Symm (fun a b : ℤ => a = b) := by
  constructor
  intro a b hab
  exact hab.symm

example : IsTrans ℕ (fun a b : ℕ => a ≤ b) := by
  constructor
  intro a b c hab hbc
  exact le_trans hab hbc
