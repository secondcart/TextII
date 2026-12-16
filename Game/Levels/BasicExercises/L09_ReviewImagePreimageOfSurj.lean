import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 9
Title "演習28.4-B：全射なら等式が成立"

Introduction "全射性は逆方向の包含に必要です。"

/-- 演習28.4-B：全射なら等式が成立。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  Hint "相互包含に分けます。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm
  Hint "先ほどの包含を使います。"
  Hint (hidden := true) "入力例：`exact TextII.reviewImagePreimageSubset f T`。変数名は画面に合わせてください。"
  exact TextII.reviewImagePreimageSubset f T
  Hint "逆方向の元を取ります。"
  Hint (hidden := true) "入力例：`intro y hy`。変数名は画面に合わせてください。"
  intro y hy
  Hint "全射性で原像を選びます。"
  Hint (hidden := true) "入力例：`rcases hf y with ⟨x, hxy⟩`。変数名は画面に合わせてください。"
  rcases hf y with ⟨x, hxy⟩
  Hint "像の所属を示す証人にします。"
  Hint (hidden := true) "入力例：`refine ⟨x, ?_, hxy⟩`。変数名は画面に合わせてください。"
  refine ⟨x, ?_, hxy⟩
  Hint "逆像の所属を展開します。"
  Hint (hidden := true) "入力例：`change f x ∈ T`。変数名は画面に合わせてください。"
  change f x ∈ T
  Hint "原像の値を書き換えます。"
  Hint (hidden := true) "入力例：`rw [hxy]`。変数名は画面に合わせてください。"
  rw [hxy]
  Hint "元の所属条件です。"
  Hint (hidden := true) "入力例：`exact hy`。変数名は画面に合わせてください。"
  exact hy

NewTheorem TextII.reviewImagePreimageSubset

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 相互包含に分けます。 Lean：`apply Set.Subset.antisymm`\n2. 得られた証明を現在の結論に適用する。 先ほどの包含を使います。 Lean：`exact TextII.reviewImagePreimageSubset f T`\n3. 仮定を置くか、任意の対象を固定する。 逆方向の元を取ります。 Lean：`intro y hy`\n4. 仮定を分解し、必要な証人や条件を取り出す。 全射性で原像を選びます。 Lean：`rcases hf y with ⟨x, hxy⟩`\n5. 現在のゴールに対応する証明操作を行う。 像の所属を示す証人にします。 Lean：`refine ⟨x, ?_, hxy⟩`\n6. 定義上等しい具体的な式に読み替える。 逆像の所属を展開します。 Lean：`change f x ∈ T`\n7. 等式または同値を用いて書き換える。 原像の値を書き換えます。 Lean：`rw [hxy]`\n8. 得られた証明を現在の結論に適用する。 元の所属条件です。 Lean：`exact hy`"
