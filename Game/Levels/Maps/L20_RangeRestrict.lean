import Game.Topics.Maps

World "Maps"
Level 20
Title "制限した写像の像と部分集合の像"

Introduction "二つの集合の像の証人は数学的には同じ入力ですが、部分型では入力と所属証明を一つにまとめています。"

/-- 制限した写像の像と部分集合の像。表示された命題を証明してください。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) : Set.range (TextII.restrictTo f S) = Set.image f S := by
  Hint "集合の外延性を適用します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の出力 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "二つの所属条件を存在命題に直します。"
  Hint (hidden := true) "入力例：`change (∃ x : \\{x : α // x ∈ S}, f x.val = y) ↔ (∃ x ∈ S, f x = y)`。変数名は画面に合わせてください。"
  change (∃ x : {x : α // x ∈ S}, f x.val = y) ↔ (∃ x ∈ S, f x = y)
  Hint "両方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "制限した写像の像に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "部分型の入力と等式を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨x, hx⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨x, hx⟩
  Hint "値・所属証明・出力の等号を渡します。"
  Hint (hidden := true) "入力例：`exact ⟨x.val, x.property, hx⟩`。変数名は画面に合わせてください。"
  exact ⟨x.val, x.property, hx⟩
  Hint "逆向きの所属を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "入力・所属証明・等式を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨x, hxS, hx⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨x, hxS, hx⟩
  Hint "入力と所属証明を部分型にまとめます。"
  Hint (hidden := true) "入力例：`exact ⟨⟨x, hxS⟩, hx⟩`。変数名は画面に合わせてください。"
  exact ⟨⟨x, hxS⟩, hx⟩

Conclusion "部分型による制限と部分集合の像の関係が証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を適用します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の出力 y を取ります。 Lean：`intro y`\n3. 定義上等しい具体的な式に読み替える。 二つの所属条件を存在命題に直します。 Lean：`change (∃ x : {x : α // x ∈ S}, f x.val = y) ↔ (∃ x ∈ S, f x = y)`\n4. 結論を構成する条件を個別に示す。 両方向を証明します。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 制限した写像の像に属すると仮定します。 Lean：`intro h`\n6. 仮定を分解し、必要な証人や条件を取り出す。 部分型の入力と等式を取り出します。 Lean：`rcases h with ⟨x, hx⟩`\n7. 得られた証明を現在の結論に適用する。 値・所属証明・出力の等号を渡します。 Lean：`exact ⟨x.val, x.property, hx⟩`\n8. 仮定を置くか、任意の対象を固定する。 逆向きの所属を仮定します。 Lean：`intro h`\n9. 仮定を分解し、必要な証人や条件を取り出す。 入力・所属証明・等式を取り出します。 Lean：`rcases h with ⟨x, hxS, hx⟩`\n10. 得られた証明を現在の結論に適用する。 入力と所属証明を部分型にまとめます。 Lean：`exact ⟨⟨x, hxS⟩, hx⟩`"
