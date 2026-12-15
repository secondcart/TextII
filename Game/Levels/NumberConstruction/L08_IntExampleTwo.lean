import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 8
Title "演習26.3(1)-B：整数−3の二つの表現"

Introduction "演習26.3(1)-B：整数−3の二つの表現。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(1)-B：整数−3の二つの表現。 -/
Statement : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  Hint "代表元の関係を示します。"
  apply TextII.intMkEqOfRel
  Hint "交差和を書きます。"
  change 0 + 5 = 3 + 2
  Hint "両辺を計算します。"
  norm_num

NewTheorem TextII.intExampleOne

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
