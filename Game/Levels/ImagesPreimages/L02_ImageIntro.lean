import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 2
Title "像への所属を証明する"

Introduction "入力 x が S に属するなら、出力 f x は S の像に属します。"

/-- 像への所属を証明する。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (x : α) (hx : x ∈ S) : f x ∈ f '' S := by
  Hint "像の所属を存在命題に展開します。"
  Hint (hidden := true) "入力例：`change ∃ a ∈ S, f a = f x`。変数名は画面に合わせてください。"
  change ∃ a ∈ S, f a = f x
  Hint "証人を x に選び、所属と等号の二つのゴールを作ります。"
  Hint (hidden := true) "入力例：`refine ⟨x, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨x, ?_, ?_⟩
  Hint "x が S に属することは仮定 hx です。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx
  Hint "f x = f x を証明します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl


Conclusion "証人、所属、出力の等号をそろえます。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 像の所属を存在命題に展開します。 Lean：`change ∃ a ∈ S, f a = f x`\n2. 現在のゴールに対応する証明操作を行う。 証人を x に選び、所属と等号の二つのゴールを作ります。 Lean：`refine ⟨x, ?_, ?_⟩`\n3. 得られた証明を現在の結論に適用する。 x が S に属することは仮定 hx です。 Lean：`exact hx`\n4. 両辺が定義上等しいことを確認する。 f x = f x を証明します。 Lean：`rfl`"
