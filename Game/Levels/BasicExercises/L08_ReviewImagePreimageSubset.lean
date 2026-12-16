import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 8
Title "演習28.4-A：像と逆像の包含"

Introduction "単射性も全射性も不要です。逆像と逆写像を混同しないでください。"

/-- 演習28.4-A：像と逆像の包含。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  Hint "左辺の元を取ります。"
  Hint (hidden := true) "入力例：`intro y hy`。変数名は画面に合わせてください。"
  intro y hy
  Hint "像の所属から原像を取り出します。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨x, hx, hxy⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨x, hx, hxy⟩
  Hint "逆像への所属条件を展開します。"
  Hint (hidden := true) "入力例：`change f x ∈ T at hx`。変数名は画面に合わせてください。"
  change f x ∈ T at hx
  Hint "原像の値で書き換えます。"
  Hint (hidden := true) "入力例：`rw [hxy] at hx`。変数名は画面に合わせてください。"
  rw [hxy] at hx
  Hint "得られた所属が目標です。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx

NewTheorem TextII.imageInterIffInjective

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 左辺の元を取ります。 Lean：`intro y hy`\n2. 仮定を分解し、必要な証人や条件を取り出す。 像の所属から原像を取り出します。 Lean：`rcases hy with ⟨x, hx, hxy⟩`\n3. 定義上等しい具体的な式に読み替える。 逆像への所属条件を展開します。 Lean：`change f x ∈ T at hx`\n4. 等式または同値を用いて書き換える。 原像の値で書き換えます。 Lean：`rw [hxy] at hx`\n5. 得られた証明を現在の結論に適用する。 得られた所属が目標です。 Lean：`exact hx`"
