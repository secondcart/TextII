import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 2
Title "整数の関係：反射性"

Introduction "整数の関係：反射性。定義と既習の定理を一つずつ使いましょう。"

/-- 整数の関係：反射性。 -/
Statement (p : TextII.IntPair) : TextII.intRel p p := by
  Hint "定義を展開します。"
  change p.1 + p.2 = p.2 + p.1
  Hint "加法の交換法則です。"
  exact Nat.add_comm p.1 p.2

NewDefinition TextII.IntPair
NewTheorem TextII.intPairExample

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
