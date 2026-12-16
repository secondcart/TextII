import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 36
Title "全射なら逆像の像は元の集合"

Introduction "全射なら終域に到達できない元がないので、逆像の像で元の集合に戻れます。"

/-- 全射なら逆像の像は元の集合。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  Hint "双方向の包含を証明します。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm
  Hint "演習15.5-Aの一般定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.imagePreimageSubset f T`。変数名は画面に合わせてください。"
  exact TextII.imagePreimageSubset f T
  Hint "逆方向：T に属する任意の出力 y を取ります。"
  Hint (hidden := true) "入力例：`intro y hy`。変数名は画面に合わせてください。"
  intro y hy
  Hint "全射性から y を与える入力 x を得ます。"
  Hint (hidden := true) "入力例：`rcases hf y with ⟨x, heq⟩`。変数名は画面に合わせてください。"
  rcases hf y with ⟨x, heq⟩
  Hint "x を像の証人に選び、逆像への所属を残します。"
  Hint (hidden := true) "入力例：`refine ⟨x, ?_, heq⟩`。変数名は画面に合わせてください。"
  refine ⟨x, ?_, heq⟩
  Hint "逆像への所属を展開します。"
  Hint (hidden := true) "入力例：`change f x ∈ T`。変数名は画面に合わせてください。"
  change f x ∈ T
  Hint "f x を y に書き換えます。"
  Hint (hidden := true) "入力例：`rw [heq]`。変数名は画面に合わせてください。"
  rw [heq]
  Hint "y の所属を使います。"
  Hint (hidden := true) "入力例：`exact hy`。変数名は画面に合わせてください。"
  exact hy

NewTheorem TextII.imagePreimageSubset

Conclusion "像の逆像には単射性、逆像の像には全射性が関係します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 双方向の包含を証明します。 Lean：`apply Set.Subset.antisymm`\n2. 得られた証明を現在の結論に適用する。 演習15.5-Aの一般定理を使います。 Lean：`exact TextII.imagePreimageSubset f T`\n3. 仮定を置くか、任意の対象を固定する。 逆方向：T に属する任意の出力 y を取ります。 Lean：`intro y hy`\n4. 仮定を分解し、必要な証人や条件を取り出す。 全射性から y を与える入力 x を得ます。 Lean：`rcases hf y with ⟨x, heq⟩`\n5. 現在のゴールに対応する証明操作を行う。 x を像の証人に選び、逆像への所属を残します。 Lean：`refine ⟨x, ?_, heq⟩`\n6. 定義上等しい具体的な式に読み替える。 逆像への所属を展開します。 Lean：`change f x ∈ T`\n7. 等式または同値を用いて書き換える。 f x を y に書き換えます。 Lean：`rw [heq]`\n8. 得られた証明を現在の結論に適用する。 y の所属を使います。 Lean：`exact hy`"
