import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 32
Title "商型上の有理数：1/2+1/2"

Introduction "商型上の有理数：1/2+1/2。定義と既習の定理を一つずつ使いましょう。"

/-- 商型上の有理数：1/2+1/2。 -/
Statement : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  Hint "代表元の計算を同値関係に帰着します。"
  apply Quotient.sound
  Hint "交差積を明示します。"
  change (4 : ℤ) * 1 = 4 * 1
  Hint "計算します。"
  norm_num

NewDefinition TextII.ratAdd
NewTheorem TextII.ratMulRespect

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
