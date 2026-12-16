import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 37
Title "補足：逆像の像は値域との共通部分"

Introduction "逆像を取ってから像を取ると、T のうち実際に値として現れる元だけが残ります。"

/-- 補足：逆像の像は値域との共通部分。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) = T ∩ Set.range f := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の出力 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "逆像の像への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "逆像に属する入力 x と出力の等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨x, hx, heq⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨x, hx, heq⟩
  Hint "T と値域への所属を別々に示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "逆像への所属を展開します。"
  Hint (hidden := true) "入力例：`change f x ∈ T at hx`。変数名は画面に合わせてください。"
  change f x ∈ T at hx
  Hint "y を f x に置き換えます。"
  Hint (hidden := true) "入力例：`rw [← heq]`。変数名は画面に合わせてください。"
  rw [← heq]
  Hint "f x の所属を使います。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx
  Hint "同じ入力が値域への所属の証人になります。"
  Hint (hidden := true) "入力例：`exact ⟨x, heq⟩`。変数名は画面に合わせてください。"
  exact ⟨x, heq⟩
  Hint "逆方向：T と値域の共通部分への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "T への所属と値域の証人を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨hy, ⟨x, heq⟩⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨hy, ⟨x, heq⟩⟩
  Hint "x を像の証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨x, ?_, heq⟩`。変数名は画面に合わせてください。"
  refine ⟨x, ?_, heq⟩
  Hint "逆像への所属条件を展開します。"
  Hint (hidden := true) "入力例：`change f x ∈ T`。変数名は画面に合わせてください。"
  change f x ∈ T
  Hint "f x を y に書き換えます。"
  Hint (hidden := true) "入力例：`rw [heq]`。変数名は画面に合わせてください。"
  rw [heq]
  Hint "y の T への所属を使います。"
  Hint (hidden := true) "入力例：`exact hy`。変数名は画面に合わせてください。"
  exact hy


Conclusion "全射の場合に等号が成立する理由も、この定理から説明できます。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の出力 y を取ります。 Lean：`intro y`\n3. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 逆像の像への所属を仮定します。 Lean：`intro h`\n5. 仮定を分解し、必要な証人や条件を取り出す。 逆像に属する入力 x と出力の等号を取り出します。 Lean：`rcases h with ⟨x, hx, heq⟩`\n6. 結論を構成する条件を個別に示す。 T と値域への所属を別々に示します。 Lean：`constructor`\n7. 定義上等しい具体的な式に読み替える。 逆像への所属を展開します。 Lean：`change f x ∈ T at hx`\n8. 等式または同値を用いて書き換える。 y を f x に置き換えます。 Lean：`rw [← heq]`\n9. 得られた証明を現在の結論に適用する。 f x の所属を使います。 Lean：`exact hx`\n10. 得られた証明を現在の結論に適用する。 同じ入力が値域への所属の証人になります。 Lean：`exact ⟨x, heq⟩`\n11. 仮定を置くか、任意の対象を固定する。 逆方向：T と値域の共通部分への所属を仮定します。 Lean：`intro h`\n12. 仮定を分解し、必要な証人や条件を取り出す。 T への所属と値域の証人を取り出します。 Lean：`rcases h with ⟨hy, ⟨x, heq⟩⟩`\n13. 現在のゴールに対応する証明操作を行う。 x を像の証人に選びます。 Lean：`refine ⟨x, ?_, heq⟩`\n14. 定義上等しい具体的な式に読み替える。 逆像への所属条件を展開します。 Lean：`change f x ∈ T`\n15. 等式または同値を用いて書き換える。 f x を y に書き換えます。 Lean：`rw [heq]`\n16. 得られた証明を現在の結論に適用する。 y の T への所属を使います。 Lean：`exact hy`"
