import Game.Topics.Bijections

World "Bijections"
Level 2
Title "一次写像は単射"

Introduction "affine は実数を 2x+1 に対応させる写像です。出力の等号から入力の等号を導きます。"

/-- 一次写像は単射。 -/
Statement : Function.Injective TextII.affine := by
  Hint "任意の実数 a, b と affine a = affine b を仮定します。"
  intro a b hab
  Hint "一次写像の定義を仮定に展開します。"
  change 2 * a + 1 = 2 * b + 1 at hab
  Hint "一次式の等号から a = b を導きます。"
  linarith

NewDefinition TextII.affine

Conclusion "一次式の計算は linarith に任せ、単射性の論理構造を意識します。"
