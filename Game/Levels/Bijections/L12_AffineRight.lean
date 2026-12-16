import Game.Topics.Bijections

World "Bijections"
Level 12
Title "一次写像の逆：右から合成"

Introduction "もう一方の合成 f ∘ g = id も確認します。"

/-- 一次写像の逆：右から合成。 -/
Statement : TextII.affine ∘ TextII.affineInv = id := by
  Hint "任意の出力 y について値の等号を示します。"
  Hint (hidden := true) "入力例：`funext y`。変数名は画面に合わせてください。"
  funext y
  Hint "affineInv の後に affine を作用させます。"
  Hint (hidden := true) "入力例：`change 2 * ((y - 1) / 2) + 1 = y`。変数名は画面に合わせてください。"
  change 2 * ((y - 1) / 2) + 1 = y
  Hint "計算によって元の y に戻ることを示します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring


Conclusion "両方の等式が成立したので affineInv は逆写像です。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 任意の出力 y について値の等号を示します。 Lean：`funext y`\n2. 定義上等しい具体的な式に読み替える。 affineInv の後に affine を作用させます。 Lean：`change 2 * ((y - 1) / 2) + 1 = y`\n3. 環の演算規則で多項式の等式を確認する。 計算によって元の y に戻ることを示します。 Lean：`ring`"
