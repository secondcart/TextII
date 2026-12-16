import Game.Topics.Maps

World "Maps"
Level 22
Title "足してから二乗する"

Introduction "addOne は実数に1を足す写像です。まず1を足し、次に平方を取ります。"

/-- 足してから二乗する。表示された命題を証明してください。 -/
Statement (x : ℝ) : (TextII.squareMap ∘ TextII.addOne) x = (x + 1) ^ 2 := by
  Hint "合成と二つの写像の定義から成立します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.addOne

Conclusion "合成の値は (x+1)² です。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 合成と二つの写像の定義から成立します。 Lean：`rfl`"
