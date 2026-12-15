import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 8
Title "演習28.4-A：像と逆像の包含"

Introduction "単射性も全射性も不要です。逆像と逆写像を混同しないでください。"

/-- 演習28.4-A：像と逆像の包含。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  Hint "左辺の元を取ります。"
  intro y hy
  Hint "像の所属から原像を取り出します。"
  rcases hy with ⟨x, hx, hxy⟩
  Hint "逆像への所属条件を展開します。"
  change f x ∈ T at hx
  Hint "原像の値で書き換えます。"
  rw [hxy] at hx
  Hint "得られた所属が目標です。"
  exact hx

NewTheorem TextII.imageInterIffInjective

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
