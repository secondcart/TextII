import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 7
Title "像の共通部分と単射性の必要十分条件"

Introduction "
集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

二方向で何を仮定し何を示すのかを確認します。
"

/-- 像の共通部分と単射性の必要十分条件。 -/
Statement {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  Hint (strict := true) "二方向の含意に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "集合の等式から単射性を得る補助定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.injOfImageInter {f}`"
  exact TextII.injOfImageInter f
  Hint (strict := true) "単射性と任意の二集合を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf S T`"
  intro hf S T
  Hint (strict := true) "単射性から等号を得る補助定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.reviewImageInterOfInj {f} {hf} {S} {T}`"
  exact TextII.reviewImageInterOfInj f hf S T

NewTheorem TextII.injOfImageInter

Conclusion "
### 紙の証明
すべての集合で等式が成り立つなら、二つの一点集合に適用して単射性を得る。逆に単射なら、両方の像から得た同じ値の原像は一致し、共通部分の像に入る。反対の包含は常に成り立つ。
"
