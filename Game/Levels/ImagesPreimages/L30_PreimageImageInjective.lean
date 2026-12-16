import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 30
Title "単射なら像の逆像は元の集合"

Introduction "単射の場合は余計な入力が追加されません。"

/-- 単射なら像の逆像は元の集合。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S : Set α) : f ⁻¹' (f '' S) = S := by
  Hint "双方向の包含を証明します。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm
  Hint "像の逆像に属する任意の入力 x を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "逆像の所属条件を展開します。"
  Hint (hidden := true) "入力例：`change f x ∈ f '' S at hx`。変数名は画面に合わせてください。"
  change f x ∈ f '' S at hx
  Hint "S に属し f x と同じ値を与える入力 s を取り出します。"
  Hint (hidden := true) "入力例：`rcases hx with ⟨s, hs, heq⟩`。変数名は画面に合わせてください。"
  rcases hx with ⟨s, hs, heq⟩
  Hint (strict := true) "単射性から入力の等号を得ます。"
  Hint (hidden := true) "入力例：`have he : s = x := hf heq`。変数名は画面に合わせてください。"
  have he : s = x := hf heq
  Hint "x を s に書き換えます。"
  Hint (hidden := true) "入力例：`rw [← he]`。変数名は画面に合わせてください。"
  rw [← he]
  Hint "s の所属を使います。"
  Hint (hidden := true) "入力例：`exact hs`。変数名は画面に合わせてください。"
  exact hs
  Hint "逆方向は演習15.4-Aの一般定理です。"
  Hint (hidden := true) "入力例：`exact TextII.subsetPreimageImage f S`。変数名は画面に合わせてください。"
  exact TextII.subsetPreimageImage f S

NewTheorem TextII.subsetPreimageImage

Conclusion "単射性が像の逆像の等号を保証します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 双方向の包含を証明します。 Lean：`apply Set.Subset.antisymm`\n2. 仮定を置くか、任意の対象を固定する。 像の逆像に属する任意の入力 x を取ります。 Lean：`intro x hx`\n3. 定義上等しい具体的な式に読み替える。 逆像の所属条件を展開します。 Lean：`change f x ∈ f '' S at hx`\n4. 仮定を分解し、必要な証人や条件を取り出す。 S に属し f x と同じ値を与える入力 s を取り出します。 Lean：`rcases hx with ⟨s, hs, heq⟩`\n5. 後で利用する中間結果を証明する。 単射性から入力の等号を得ます。 Lean：`have he : s = x := hf heq`\n6. 等式または同値を用いて書き換える。 x を s に書き換えます。 Lean：`rw [← he]`\n7. 得られた証明を現在の結論に適用する。 s の所属を使います。 Lean：`exact hs`\n8. 得られた証明を現在の結論に適用する。 逆方向は演習15.4-Aの一般定理です。 Lean：`exact TextII.subsetPreimageImage f S`"
