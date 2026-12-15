import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 7
Title "順序の保存と反映"

Introduction "順序の保存と反映。定義と既習の定理を一つずつ使いましょう。"

/-- 順序の保存と反映。 -/
Statement (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  Hint "順序同型には両方向の含意が必要です。"
  change x + 1 ≤ y + 1 ↔ x ≤ y
  Hint "整数の順序を利用します。"
  omega

NewTheorem TextII.shiftMonotone

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
