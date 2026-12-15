import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 6
Title "同じ全単射は順序を保つ"

Introduction "同じ全単射は順序を保つ。定義と既習の定理を一つずつ使いましょう。"

/-- 同じ全単射は順序を保つ。 -/
Statement : Monotone TextII.shiftEquiv := by
  Hint "大小関係を仮定します。"
  intro x y hxy
  Hint "1を足す写像の定義を展開します。"
  change x + 1 ≤ y + 1
  Hint "両辺に同じ数を足しても順序は保たれます。"
  omega

NewTheorem TextII.shiftNotAdd

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
