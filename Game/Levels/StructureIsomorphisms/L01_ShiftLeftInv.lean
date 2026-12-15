import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 1
Title "1だけ移動する写像の左逆"

Introduction "1だけ移動する写像の左逆。定義と既習の定理を一つずつ使いましょう。"

/-- 1だけ移動する写像の左逆。 -/
Statement (n : ℤ) : (n + 1) - 1 = n := by
  Hint "1を足した後で1を引くと元に戻ります。"
  omega


Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
