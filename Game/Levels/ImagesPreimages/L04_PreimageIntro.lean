import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 4
Title "逆像への所属を証明する"

Introduction "像の場合と違い、存在命題の証人を選ぶ必要はありません。"

/-- 逆像への所属を証明する。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) (x : α) (hx : f x ∈ T) : x ∈ f ⁻¹' T := by
  Hint "逆像への所属を値の所属に展開します。"
  Hint (hidden := true) "入力例：`change f x ∈ T`。変数名は画面に合わせてください。"
  change f x ∈ T
  Hint "仮定 hx がそのまま使えます。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx


Conclusion "逆像の定義を確認しました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 逆像への所属を値の所属に展開します。 Lean：`change f x ∈ T`\n2. 得られた証明を現在の結論に適用する。 仮定 hx がそのまま使えます。 Lean：`exact hx`"
