import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 6
Title "冪集合の包含"

Introduction "A ⊆ B なら A の部分集合は B の部分集合でもあります。集合を取る intro と元を取る intro を区別しましょう。"

/-- 冪集合の包含。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) (hAB : A ⊆ B) : Set.powerset A ⊆ Set.powerset B := by
  Hint "冪集合の任意の元 S は集合です。"
  Hint (hidden := true) "入力例：`intro S hS`。変数名は画面に合わせてください。"
  intro S hS
  Hint "仮定を部分集合の関係に展開します。"
  Hint (hidden := true) "入力例：`change S ⊆ A at hS`。変数名は画面に合わせてください。"
  change S ⊆ A at hS
  Hint "ゴールも部分集合の関係に展開します。"
  Hint (hidden := true) "入力例：`change S ⊆ B`。変数名は画面に合わせてください。"
  change S ⊆ B
  Hint "今度は S の任意の元 x を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint (strict := true) "S ⊆ A を使って x ∈ A を得ます。"
  Hint (hidden := true) "入力例：`have hxA : x ∈ A := hS hx`。変数名は画面に合わせてください。"
  have hxA : x ∈ A := hS hx
  Hint "A ⊆ B を使って x ∈ B を得ます。"
  Hint (hidden := true) "入力例：`exact hAB hxA`。変数名は画面に合わせてください。"
  exact hAB hxA

Conclusion "二段階の包含と、二種類の型を確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 冪集合の任意の元 S は集合です。 Lean：`intro S hS`\n2. 定義上等しい具体的な式に読み替える。 仮定を部分集合の関係に展開します。 Lean：`change S ⊆ A at hS`\n3. 定義上等しい具体的な式に読み替える。 ゴールも部分集合の関係に展開します。 Lean：`change S ⊆ B`\n4. 仮定を置くか、任意の対象を固定する。 今度は S の任意の元 x を取ります。 Lean：`intro x hx`\n5. 後で利用する中間結果を証明する。 S ⊆ A を使って x ∈ A を得ます。 Lean：`have hxA : x ∈ A := hS hx`\n6. 得られた証明を現在の結論に適用する。 A ⊆ B を使って x ∈ B を得ます。 Lean：`exact hAB hxA`"
