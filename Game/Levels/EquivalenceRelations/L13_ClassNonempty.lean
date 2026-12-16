import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 13
Title "分割の準備：各同値類は空でない"

Introduction "
`classes R` の元 S は一つの同値類、つまり集合です。S が空でないことを示すために、どんな元を取り出せるでしょうか。
"

/-- 分割の準備：各同値類は空でない。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  Hint (strict := true) "{S} が a の同値類であるという等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hS} with ⟨a, heq⟩`"
  rcases hS with ⟨a, heq⟩
  Hint (strict := true) "{S} をその同値類に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {S}`"
  subst S
  Hint (strict := true) "{a} 自身を存在命題の証人として与えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{a}, {h}.refl {a}⟩`"
  exact ⟨a, h.refl a⟩

NewDefinition TextII.classes

Conclusion "
### 紙の証明
S が同値類全体に属するという定義から、S を a の類と書けます。反射性から a はその類に属します。したがって S の元が少なくとも一つ存在します。
"
