import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 14
Title "A* の外では g の原像が存在する"

Introduction "A₀ は A* の一部です。g の像に属さないと仮定すると A₀ に属するので矛盾します。"

/-- A* の外では g の原像が存在する。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  Hint "命題について古典論理を利用します。"
  classical
  Hint "g の原像が存在しないと仮定します。"
  by_contra hr
  Hint "a が A* に属することを示せば矛盾します。"
  apply ha
  Hint "所属する段階を示します。"
  apply (TextII.sbStarMem f g a).mpr
  Hint "出発点の段階0を選びます。"
  refine ⟨0, ?_⟩
  Hint "原像がないことは A₀ への所属と定義上同じです。"
  exact hr

NewTheorem TextII.sbStarClosed

Conclusion "ここで証明した内容を次の問題でも利用します。"
