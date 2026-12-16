import Game.Topics.Maps

World "Maps"
Level 33
Title "演習13.6-B：足してから二倍する"

Introduction "今度は g、次に f を作用させます。"

/-- 演習13.6-B：足してから二倍する。表示された命題を証明してください。 -/
Statement : TextII.doubleMap ∘ TextII.addOne = (fun x : ℝ => 2 * x + 2) := by
  Hint "任意の入力を取ります。"
  Hint (hidden := true) "入力例：`funext x`。変数名は画面に合わせてください。"
  funext x
  Hint "合成と写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change 2 * (x + 1) = 2 * x + 2`。変数名は画面に合わせてください。"
  change 2 * (x + 1) = 2 * x + 2
  Hint "分配法則による等式を示します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewTheorem TextII.addAfterDouble

Conclusion "f ∘ g の式は 2x+2 です。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 任意の入力を取ります。 Lean：`funext x`\n2. 定義上等しい具体的な式に読み替える。 合成と写像の定義を展開します。 Lean：`change 2 * (x + 1) = 2 * x + 2`\n3. 環の演算規則で多項式の等式を確認する。 分配法則による等式を示します。 Lean：`ring`"
