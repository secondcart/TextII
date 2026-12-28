import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 9
Title "全射なら逆像の像は元の集合に等しい"

Introduction "
第8問の包含を逆向きにも示すには、`T` の各元に何があればよいでしょうか。結論を直接与える定理を使わず、全射性から入力を探しましょう。
"

/-- 全射なら逆像の像は元の集合に等しい。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  Hint "等号を二つの包含から示します。"
  Hint (hidden := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint "写し直した値が外には出ないことは、第8問で確かめました。"
  Hint (hidden := true) "入力例　`exact TextII.reviewImagePreimageSubset {f} {T}`"
  exact TextII.reviewImagePreimageSubset f T
  Hint "今度は元の集合から任意の出力を取ります。"
  Hint (hidden := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "全射性にその出力を渡し、入力を一つ取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} {y} with ⟨x, hxy⟩`"
  rcases hf y with ⟨x, hxy⟩
  Hint "取り出した入力と等式を像の所属に使い、逆像への所属だけを残します。"
  Hint (hidden := true) "入力例　`refine ⟨{x}, ?_, {hxy}⟩`"
  refine ⟨x, ?_, hxy⟩
  Hint "逆像の条件を出力についての所属に直します。"
  Hint (hidden := true) "入力例　`change {f} {x} ∈ {T}`"
  change f x ∈ T
  Hint "全射性から得た等式で出力を書き換えます。"
  Hint (hidden := true) "入力例　`rw [{hxy}]`"
  rw [hxy]
  Hint "最初に選んだ出力の所属を使います。"
  Hint (hidden := true) "入力例　`exact {hy}`"
  exact hy

NewTheorem TextII.reviewImagePreimageSubset
DisabledTheorem TextII.imagePreimageOfSurjective

Conclusion "
### 紙の証明
逆像の像は第8問より `T` に含まれます。逆に `y ∈ T` なら、全射性から `f x = y` となる `x` を選べます。`f x ∈ T` なので `x` は逆像に入り、`y` はその像に戻ります。
"
