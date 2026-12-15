import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 33
Title "商型上の有理数：1/2×2/1"

Introduction "商型上の有理数：1/2×2/1。定義と既習の定理を一つずつ使いましょう。"

/-- 商型上の有理数：1/2×2/1。 -/
Statement : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  Hint "代表元の同値関係に帰着します。"
  apply Quotient.sound
  Hint "交差積を明示します。"
  change (2 : ℤ) * 1 = 2 * 1
  Hint "計算します。"
  norm_num

NewDefinition TextII.ratMul
NewTheorem TextII.ratAddHalf

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
