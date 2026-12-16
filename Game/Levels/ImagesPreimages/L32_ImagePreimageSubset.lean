import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 32
Title "演習15.5-A：逆像の像からの包含"

Introduction "演習15.4とは操作の順序が反対です。今度は終域の部分集合から始めます。"

/-- 演習15.5-A：逆像の像からの包含。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  Hint "逆像の像に属する任意の出力 y を取ります。"
  Hint (hidden := true) "入力例：`intro y hy`。変数名は画面に合わせてください。"
  intro y hy
  Hint "逆像に属する入力 x と出力の等号を得ます。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨x, hx, heq⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨x, hx, heq⟩
  Hint "逆像の所属を展開します。"
  Hint (hidden := true) "入力例：`change f x ∈ T at hx`。変数名は画面に合わせてください。"
  change f x ∈ T at hx
  Hint "f x を y に書き換えます。"
  Hint (hidden := true) "入力例：`rw [heq] at hx`。変数名は画面に合わせてください。"
  rw [heq] at hx
  Hint "y が T に属することが得られました。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx


Conclusion "逆像の像は元の集合より大きくなりません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 逆像の像に属する任意の出力 y を取ります。 Lean：`intro y hy`\n2. 仮定を分解し、必要な証人や条件を取り出す。 逆像に属する入力 x と出力の等号を得ます。 Lean：`rcases hy with ⟨x, hx, heq⟩`\n3. 定義上等しい具体的な式に読み替える。 逆像の所属を展開します。 Lean：`change f x ∈ T at hx`\n4. 等式または同値を用いて書き換える。 f x を y に書き換えます。 Lean：`rw [heq] at hx`\n5. 得られた証明を現在の結論に適用する。 y が T に属することが得られました。 Lean：`exact hx`"
