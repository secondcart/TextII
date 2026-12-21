import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 10
Title "出発点となる集合 A₀"

Introduction "
二方向の単射 `f : α → β` と `g : β → α` から全単射を作ります。g を逆向きにたどれないのは、α のどの点でしょうか。

その点を集めて A₀ とし、f で進み g で戻るたびに A₁、A₂、… を作ります。全段階の和集合 `A*` を「星印の集合」と呼びます。
"

/-- 出発点となる集合 A₀。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStage f g 0 ↔ a ∉ Set.range g := by
  Hint "第 0 段階の定義で、像の補集合への所属を読み直しましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.sbStage

Conclusion "
### 紙の証明
第 0 段階 A₀ は g の像の補集合です。したがって a が A₀ に入ることは、`g b = a` を満たす b が一つもないことと同値です。
"
