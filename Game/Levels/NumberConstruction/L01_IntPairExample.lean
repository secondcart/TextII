import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 1
Title "形式的な差の同値性"

Introduction "形式的な差の同値性。定義と既習の定理を一つずつ使いましょう。"

/-- 形式的な差の同値性。 -/
Statement : TextII.intRel (3, 1) (5, 3) := by
  Hint "同値関係を自然数の等式に直します。"
  change 3 + 3 = 1 + 5
  Hint "両辺を計算します。"
  norm_num

NewDefinition TextII.intRel

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
