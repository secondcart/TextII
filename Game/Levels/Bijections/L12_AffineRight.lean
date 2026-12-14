import Game.Topics.Bijections

World "Bijections"
Level 12
Title "一次写像の逆：右から合成"

Introduction "もう一方の合成 f ∘ g = id も確認します。"

/-- 一次写像の逆：右から合成。 -/
Statement : TextII.affine ∘ TextII.affineInv = id := by
  Hint "任意の出力 y について値の等号を示します。"
  funext y
  Hint "affineInv の後に affine を作用させます。"
  change 2 * ((y - 1) / 2) + 1 = y
  Hint "計算によって元の y に戻ることを示します。"
  ring


Conclusion "両方の等式が成立したので affineInv は逆写像です。"
