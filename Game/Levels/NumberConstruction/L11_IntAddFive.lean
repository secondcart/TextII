import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 11
Title "加法の結果を整数5として表す"

Introduction "加法の結果を整数5として表す。定義と既習の定理を一つずつ使いましょう。"

/-- 加法の結果を整数5として表す。 -/
Statement : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  Hint "代表元に対する計算結果を使います。"
  rw [TextII.intAddMk]
  Hint "同値関係を証明します。"
  apply TextII.intMkEqOfRel
  Hint "交差和を展開します。"
  change 7 + 0 = 2 + 5
  Hint "計算して終了します。"
  norm_num

NewTheorem TextII.intAddMk

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
