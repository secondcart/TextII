import Game.Topics.Maps

World "Maps"
Level 22
Title "足してから二乗する"

Introduction "addOne は実数に1を足す写像です。まず1を足し、次に平方を取ります。"

/-- 足してから二乗する。表示された命題を証明してください。 -/
Statement (x : ℝ) : (TextII.squareMap ∘ TextII.addOne) x = (x + 1) ^ 2 := by
  Hint "合成と二つの写像の定義から成立します。"
  rfl

NewDefinition TextII.addOne

Conclusion "合成の値は (x+1)² です。"
