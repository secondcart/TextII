import Game.Topics.Bijections

World "Bijections"
Level 2
Title "一次写像は単射"

Introduction "affine は実数を 2x+1 に対応させる写像です。出力の等号から入力の等号を導きます。"

/-- 一次写像は単射。 -/
Statement : Function.Injective TextII.affine := by
  Hint "任意の実数 a, b と affine a = affine b を仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "一次写像の定義を仮定に展開します。"
  Hint (hidden := true) "入力例：`change 2 * a + 1 = 2 * b + 1 at hab`。変数名は画面に合わせてください。"
  change 2 * a + 1 = 2 * b + 1 at hab
  Hint "一次式の等号から a = b を導きます。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewDefinition TextII.affine

Conclusion "一次式の計算は linarith に任せ、単射性の論理構造を意識します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の実数 a, b と affine a = affine b を仮定します。 Lean：`intro a b hab`\n2. 定義上等しい具体的な式に読み替える。 一次写像の定義を仮定に展開します。 Lean：`change 2 * a + 1 = 2 * b + 1 at hab`\n3. 線形の等式・不等式から結論を導く。 一次式の等号から a = b を導きます。 Lean：`linarith`"
