import Game.Topics.EquivalenceRelations

/-! 通常の Lean で試す補助教材。calc はゲーム内の Typewriter では使わない。 -/

example (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  intro m n hmn
  rcases hmn with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  calc
    n - m = -(m - n) := by ring
    _ = -(d * k) := by rw [hk]
    _ = d * (-k) := by ring

example (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  intro m n p hmn hnp
  rcases hmn with ⟨k, hk⟩
  rcases hnp with ⟨l, hl⟩
  refine ⟨k+l, ?_⟩
  calc
    m - p = (m - n) + (n - p) := by ring
    _ = d * k + d * l := by rw [hk, hl]
    _ = d * (k+l) := by ring

#eval (-5 : ℤ) % 4
#eval (6 : ℤ) % 4

-- 対称性だけでなく反対称性も成り立つ同値関係は等号と一致する。
example {α : Type*} {R : α → α → Prop} (h : Equivalence R)
    (ha : TextII.RelAntisymm R) (a b : α) : R a b ↔ a = b := by
  constructor
  · intro hab
    exact ha a b hab (h.symm hab)
  · intro heq
    subst b
    exact h.refl a
