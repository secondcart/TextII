import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 2
Title "1だけ移動する写像の右逆"

Introduction "1だけ移動する写像の右逆。定義と既習の定理を一つずつ使いましょう。"

/-- 1だけ移動する写像の右逆。 -/
Statement (n : ℤ) : (n - 1) + 1 = n := by
  Hint "逆の順に操作しても元に戻ります。"
  omega

NewTheorem TextII.shiftLeftInv

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
