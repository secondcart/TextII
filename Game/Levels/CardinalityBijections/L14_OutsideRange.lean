import Game.Topics.CardinalityBijections

open Set
open scoped Classical

World "CardinalityBijections"
Level 14
Title "A* の外では g の原像が存在する"

Introduction "
B からの写像 g で届かない点を出発点にします。f で B へ、g で A へ戻る操作を繰り返して得た集合の和を星印の集合と呼びます。

A₀ は A* の一部です。g の像に属さないと仮定すると A₀ に属するので矛盾します。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- A* の外では g の原像が存在する。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  Hint (strict := true) "{g} の原像が存在しないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hr`"
  by_contra hr
  Hint (strict := true) "{a} が A* に属することを示せば矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {ha}`"
  apply ha
  Hint (strict := true) "所属する段階を示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.sbStarMem {f} {g} {a}).mpr`"
  apply (TextII.sbStarMem f g a).mpr
  Hint (strict := true) "出発点の段階0を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint (strict := true) "原像がないことは A₀ への所属と定義上同じです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hr}`"
  exact hr

NewTheorem TextII.sbStarClosed

Conclusion "
### 証明を振り返る
g の像に入らない元はすべて最初の段階 A₀ に入ります。したがって A* の外に残った元には必ず g による原像があります。
"
