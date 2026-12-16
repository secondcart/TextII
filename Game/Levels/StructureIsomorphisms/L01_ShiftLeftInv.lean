import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 1
Title "1だけ移動する写像の左逆"

Introduction "1だけ移動する写像の左逆。定義と既習の定理を一つずつ使いましょう。"

/-- 1だけ移動する写像の左逆。 -/
Statement (n : ℤ) : (n + 1) - 1 = n := by
  Hint "1を足した後で1を引くと元に戻ります。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 整数・自然数の線形算術を確認する。 1を足した後で1を引くと元に戻ります。 Lean：`omega`"
