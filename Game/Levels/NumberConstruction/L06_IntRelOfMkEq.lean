import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 6
Title "商型の等号から同値関係"

Introduction "商型の等号から同値関係。定義と既習の定理を一つずつ使いましょう。"

/-- 商型の等号から同値関係。 -/
Statement (p q : TextII.IntPair) (h : TextII.mkInt p = TextII.mkInt q) : TextII.intRel p q := by
  Hint "商型の等号を同値関係へ戻します。"
  exact Quotient.exact h

NewTheorem TextII.intMkEqOfRel

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
