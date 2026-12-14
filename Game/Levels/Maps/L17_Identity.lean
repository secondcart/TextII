import Game.Topics.Maps

World "Maps"
Level 17
Title "恒等写像"

Introduction "恒等写像 id は入力と出力が同じ写像です。"

/-- 恒等写像。表示された命題を証明してください。 -/
Statement {α : Type*} (x : α) : id x = x := by
  Hint "恒等写像は入力をそのまま返します。"
  rfl

Conclusion "合成や逆写像の基本になります。"
