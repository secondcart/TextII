import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 28
Title "演習15.4-A：像の逆像への包含"

Introduction "像を取って逆像を取ると、元の入力は必ず含まれます。"

/-- 演習15.4-A：像の逆像への包含。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) : S ⊆ f ⁻¹' (f '' S) := by
  Hint "S の任意の元 x を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "逆像への所属を値の所属に変換します。"
  Hint (hidden := true) "入力例：`change f x ∈ f '' S`。変数名は画面に合わせてください。"
  change f x ∈ f '' S
  Hint "第2問の像への所属の定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.imageIntro f S x hx`。変数名は画面に合わせてください。"
  exact TextII.imageIntro f S x hx

NewTheorem TextII.imageIntro

Conclusion "像の逆像は元の集合より小さくなりません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 S の任意の元 x を取ります。 Lean：`intro x hx`\n2. 定義上等しい具体的な式に読み替える。 逆像への所属を値の所属に変換します。 Lean：`change f x ∈ f '' S`\n3. 得られた証明を現在の結論に適用する。 第2問の像への所属の定理を使います。 Lean：`exact TextII.imageIntro f S x hx`"
