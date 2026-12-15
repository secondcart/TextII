import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 13
Title "代表元の乗法は可換"

Introduction "代表元の乗法は可換。定義と既習の定理を一つずつ使いましょう。"

/-- 代表元の乗法は可換。 -/
Statement (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  Hint "順序対の各成分を比較します。"
  apply Prod.ext
  Hint "第一成分を展開します。"
  change p.1 * q.1 + p.2 * q.2 = q.1 * p.1 + q.2 * p.2
  Hint "交換法則で整理します。"
  ring
  Hint "第二成分も展開します。"
  change p.1 * q.2 + p.2 * q.1 = q.1 * p.2 + q.2 * p.1
  Hint "交換法則で整理します。"
  ring

NewTheorem TextII.intMulLeft Prod.ext

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
