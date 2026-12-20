import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 13
Title "分割の準備：各同値類は空でない"

Introduction "
型全体を、空でなく互いに重ならない部分集合に分けたものを**分割**といい、各部分集合を**ブロック**と呼びます。第16問に向けて、同値類全体 `TextII.classes R` が分割になることを三段階で調べます。まず、一つの同値類 S に元があることを確かめます。
"

/-- 分割の準備：各同値類は空でない。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  Hint "{S} が a の同値類であるという等号を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hS} with ⟨a, heq⟩`"
  rcases hS with ⟨a, heq⟩
  Hint "{S} をその同値類に置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "反射性によって、どの元が必ずその類に入りますか。"
  Hint (hidden := true) "入力例　`exact ⟨{a}, {h}.refl {a}⟩`"
  exact ⟨a, h.refl a⟩

NewDefinition TextII.classes

Conclusion "
### 紙の証明
S が同値類全体に属するという定義から、S を a の類と書けます。反射性から a はその類に属します。したがって S の元が少なくとも一つ存在します。
"
