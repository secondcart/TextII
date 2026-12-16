import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 10
Title "像と逆像の等式から全射性"

Introduction "
第6問では一点集合を使いました。ここでは T に終域全体を選びましょう。任意の y が必ずその集合に入ることを使えます。
"

/-- 像と逆像の等式から全射性。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ T : Set β, f '' (f ⁻¹' T) = T) : Function.Surjective f := by
  Hint (strict := true) "終域の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "終域全体には任意の元が属します。途中で使う `{y} ∈ univ` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hy : {y} ∈ (Set.univ : Set {β}) := Set.mem_univ {y}`"
  have hy : y ∈ (Set.univ : Set β) := Set.mem_univ y
  Hint (strict := true) "全称命題を終域全体に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {h} Set.univ] at {hy}`"
  rw [← h Set.univ] at hy
  Hint (strict := true) "像への所属から原像を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨x, _, hxy⟩`"
  rcases hy with ⟨x, _, hxy⟩
  Hint (strict := true) "目標は `∃ a, {f} a = {y}` です。全射性の証人を示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{x}, {hxy}⟩`"
  exact ⟨x, hxy⟩

NewTheorem TextII.reviewImagePreimageOfSurj

Conclusion "
### 紙の証明
終域の任意の元 y を取る。終域全体の逆像を写すと、仮定より終域全体に一致する。したがって y はその像に属し、像の定義から f(x) = y を満たす x を得る。よって f は全射である。
"
