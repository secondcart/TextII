import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 14
Title "A* の外では g の原像が存在する"

Introduction "
`A*` の外に残った点を g で逆にたどれるでしょうか。もし原像がなければ、第10問のどの集合に入るか考えましょう。
"

/-- A* の外では g の原像が存在する。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  Hint "{g} の原像が存在しないと仮定します。"
  Hint (hidden := true) "入力例　`by_contra hr`"
  by_contra hr
  Hint "{a} が `A*` に属することを示せば矛盾します。"
  Hint (hidden := true) "入力例　`apply {ha}`"
  apply ha
  Hint "所属する段階を示します。"
  Hint (hidden := true) "入力例　`apply (TextII.sbStarMem {f} {g} {a}).mpr`"
  apply (TextII.sbStarMem f g a).mpr
  Hint "原像のない点を集めたのはどの段階でしたか。"
  Hint (hidden := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint "原像がないことは A₀ への所属と定義上同じです。"
  Hint (hidden := true) "入力例　`exact {hr}`"
  exact hr

NewTheorem TextII.sbStarClosed

Conclusion "
### 証明を振り返る
原像がなければ a は A₀ に入り、和集合 `A*` にも入ります。外側という仮定に矛盾するため、原像が存在します。ここでは `by_contra` による背理法で排中律を使いました。
"
