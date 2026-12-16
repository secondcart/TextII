import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 23
Title "像と共通部分：常に成立する包含"

Introduction "共通部分から出発すると、一つの入力が両方の集合に属します。"

/-- 像と共通部分：常に成立する包含。 -/
Statement {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∩ T) ⊆ f '' S ∩ f '' T := by
  Hint "左辺の任意の元 y と所属の仮定を取ります。"
  Hint (hidden := true) "入力例：`intro y hy`。変数名は画面に合わせてください。"
  intro y hy
  Hint "出力 y を与える共通部分の入力 x を取り出します。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨x, hx, heq⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨x, hx, heq⟩
  Hint "S の像と T の像への所属を別々に示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "x は S に属するので同じ証人が使えます。"
  Hint (hidden := true) "入力例：`exact ⟨x, hx.1, heq⟩`。変数名は画面に合わせてください。"
  exact ⟨x, hx.1, heq⟩
  Hint "x は T にも属するので同じ証人が使えます。"
  Hint (hidden := true) "入力例：`exact ⟨x, hx.2, heq⟩`。変数名は画面に合わせてください。"
  exact ⟨x, hx.2, heq⟩


Conclusion "二つの像で同じ証人を再利用できることが包含の理由です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 左辺の任意の元 y と所属の仮定を取ります。 Lean：`intro y hy`\n2. 仮定を分解し、必要な証人や条件を取り出す。 出力 y を与える共通部分の入力 x を取り出します。 Lean：`rcases hy with ⟨x, hx, heq⟩`\n3. 結論を構成する条件を個別に示す。 S の像と T の像への所属を別々に示します。 Lean：`constructor`\n4. 得られた証明を現在の結論に適用する。 x は S に属するので同じ証人が使えます。 Lean：`exact ⟨x, hx.1, heq⟩`\n5. 得られた証明を現在の結論に適用する。 x は T にも属するので同じ証人が使えます。 Lean：`exact ⟨x, hx.2, heq⟩`"
