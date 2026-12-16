import Game.Topics.OrderRelations

World "OrderRelations"
Level 2
Title "正の自然数の整除：反射性"

Introduction "教科書の自然数は正の自然数です。第4回で定義した PosNat を使用します。"

/-- 正の自然数の整除：反射性。表示された命題を証明してください。 -/
Statement : TextII.RelRefl TextII.dvdOrder := by
  Hint "任意の正の自然数 a を取ります。"
  Hint (hidden := true) "入力例：`intro a`。変数名は画面に合わせてください。"
  intro a
  Hint "整除関係を元の自然数の整除に変えます。"
  Hint (hidden := true) "入力例：`change a.val ∣ a.val`。変数名は画面に合わせてください。"
  change a.val ∣ a.val
  Hint "商として 1 を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨1, ?_⟩
  Hint "a の値がその値の 1 倍であることを示します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewDefinition TextII.dvdOrder
NewTheorem TextII.subsetPartial

Conclusion "0 を除いた部分型であることを意識しましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の正の自然数 a を取ります。 Lean：`intro a`\n2. 定義上等しい具体的な式に読み替える。 整除関係を元の自然数の整除に変えます。 Lean：`change a.val ∣ a.val`\n3. 現在のゴールに対応する証明操作を行う。 商として 1 を選びます。 Lean：`refine ⟨1, ?_⟩`\n4. 環の演算規則で多項式の等式を確認する。 a の値がその値の 1 倍であることを示します。 Lean：`ring`"
