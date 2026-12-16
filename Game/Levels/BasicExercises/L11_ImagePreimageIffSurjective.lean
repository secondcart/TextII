import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 11
Title "像と逆像の等式と全射性の必要十分条件"

Introduction "
集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

必要十分条件をまとめます。
"

/-- 像と逆像の等式と全射性の必要十分条件。 -/
Statement {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  Hint (strict := true) "二方向を示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "等式から全射性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.surjOfImagePreimage {f}`"
  exact TextII.surjOfImagePreimage f
  Hint (strict := true) "全射性と任意の集合を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf T`"
  intro hf T
  Hint (strict := true) "目標は `{f} '' {f} ⁻¹' {T} = {T}` です。全射性から等式を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.reviewImagePreimageOfSurj {f} {hf} {T}`"
  exact TextII.reviewImagePreimageOfSurj f hf T

NewTheorem TextII.surjOfImagePreimage

Conclusion "
### 紙の証明
等式が常に成り立つなら、終域全体に適用してどの元の原像も取れる。逆に全射なら T の各元は逆像の元の像として表せる。像に余分な元は入らないので等式が成立する。
"
