import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 10
Title "演習28.4-C：像と逆像の等式から全射性"

Introduction "演習28.3では一元集合を使いましたが、全射性には終域全体を選ぶと便利です。"

/-- 演習28.4-C：像と逆像の等式から全射性。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ T : Set β, f '' (f ⁻¹' T) = T) : Function.Surjective f := by
  Hint "終域の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint (strict := true) "終域全体には任意の元が属します。"
  Hint (hidden := true) "入力例：`have hy : y ∈ (Set.univ : Set β) := Set.mem_univ y`。変数名は画面に合わせてください。"
  have hy : y ∈ (Set.univ : Set β) := Set.mem_univ y
  Hint "全称命題を終域全体に適用します。"
  Hint (hidden := true) "入力例：`rw [← h Set.univ] at hy`。変数名は画面に合わせてください。"
  rw [← h Set.univ] at hy
  Hint "像への所属から原像を取ります。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨x, _, hxy⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨x, _, hxy⟩
  Hint "全射性の証人を示します。"
  Hint (hidden := true) "入力例：`exact ⟨x, hxy⟩`。変数名は画面に合わせてください。"
  exact ⟨x, hxy⟩

NewTheorem TextII.reviewImagePreimageOfSurj

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 終域の任意の元を取ります。 Lean：`intro y`\n2. 後で利用する中間結果を証明する。 終域全体には任意の元が属します。 Lean：`have hy : y ∈ (Set.univ : Set β) := Set.mem_univ y`\n3. 等式または同値を用いて書き換える。 全称命題を終域全体に適用します。 Lean：`rw [← h Set.univ] at hy`\n4. 仮定を分解し、必要な証人や条件を取り出す。 像への所属から原像を取ります。 Lean：`rcases hy with ⟨x, _, hxy⟩`\n5. 得られた証明を現在の結論に適用する。 全射性の証人を示します。 Lean：`exact ⟨x, hxy⟩`"
