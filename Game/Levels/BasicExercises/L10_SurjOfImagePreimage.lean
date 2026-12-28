import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 10
Title "全体集合を使って全射性を導く"

Introduction "
第9問の等式がどの `T` にも成り立つなら、`f` は全射でしょうか。終域のどの元にも一度に使える集合を考えましょう。
"

/-- 全体集合を使って全射性を導く。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ T : Set β, f '' (f ⁻¹' T) = T) : Function.Surjective f := by
  Hint "全射性を示すために、終域の元を一つ受け取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "今の元は、終域全体を表す集合に必ず入ります。"
  Hint (hidden := true) (strict := true) "入力例　`have hy : {y} ∈ (Set.univ : Set {β}) := Set.mem_univ {y}`"
  have hy : y ∈ (Set.univ : Set β) := Set.mem_univ y
  Hint "全体集合に仮定を使い、所属を逆像の像への所属に書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {h} Set.univ] at {hy}`"
  rw [← h Set.univ] at hy
  Hint "像に入るという事実から、入力とその出力の等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨x, _, hxy⟩`"
  rcases hy with ⟨x, _, hxy⟩
  Hint "全射性が求めるのは、この入力と等式です。"
  Hint (hidden := true) "入力例　`exact ⟨{x}, {hxy}⟩`"
  exact ⟨x, hxy⟩

NewTheorem TextII.reviewImagePreimageOfSurj

Conclusion "
### 紙の証明
任意の `y` は終域の全体集合に属します。`T = Set.univ` として仮定の等式を使えば、`y` は逆像の像に属します。したがって `f x = y` となる入力 `x` が存在し、`f` は全射です。
"
