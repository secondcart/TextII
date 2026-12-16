import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 13
Title "半順序の反例：正方向は順序を保つ"

Introduction "半順序の反例：正方向は順序を保つ。定義と既習の定理を一つずつ使いましょう。"

/-- 半順序の反例：正方向は順序を保つ。 -/
Statement : TextII.RelPreserving TextII.eqOrder TextII.chainOrder (fun x => x) := by
  Hint "二元と元の関係を取ります。"
  Hint (hidden := true) "入力例：`intro x y hxy`。変数名は画面に合わせてください。"
  intro x y hxy
  Hint "等号だけの順序を展開します。"
  Hint (hidden := true) "入力例：`change x = y at hxy`。変数名は画面に合わせてください。"
  change x = y at hxy
  Hint "終域の関係を展開します。"
  Hint (hidden := true) "入力例：`change x = y ∨ (x = false ∧ y = true)`。変数名は画面に合わせてください。"
  change x = y ∨ (x = false ∧ y = true)
  Hint "等号の場合です。"
  Hint (hidden := true) "入力例：`exact Or.inl hxy`。変数名は画面に合わせてください。"
  exact Or.inl hxy

NewDefinition TextII.RelPreserving
NewTheorem TextII.chainOrderTrans

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二元と元の関係を取ります。 Lean：`intro x y hxy`\n2. 定義上等しい具体的な式に読み替える。 等号だけの順序を展開します。 Lean：`change x = y at hxy`\n3. 定義上等しい具体的な式に読み替える。 終域の関係を展開します。 Lean：`change x = y ∨ (x = false ∧ y = true)`\n4. 得られた証明を現在の結論に適用する。 等号の場合です。 Lean：`exact Or.inl hxy`"
