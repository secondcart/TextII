import Game.Topics.Maps

World "Maps"
Level 17
Title "恒等写像"

Introduction "恒等写像 id は入力と出力が同じ写像です。"

/-- 恒等写像。表示された命題を証明してください。 -/
Statement {α : Type*} (x : α) : id x = x := by
  Hint "恒等写像は入力をそのまま返します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

Conclusion "合成や逆写像の基本になります。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 恒等写像は入力をそのまま返します。 Lean：`rfl`"
