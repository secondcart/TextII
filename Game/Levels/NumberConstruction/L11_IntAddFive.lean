import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 11
Title "加法の結果を整数5として表す"

Introduction "
一つの整数を表す組は何通りもあります。組を取り替えても同じ結果になることを交差和で確かめてから、商型の等号に移ります。

式を整理して `TextII.mkInt (7, 2) = TextII.mkInt (5, 0)` という形で考えてみましょう。
"

/-- 加法の結果を整数5として表す。 -/
Statement : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  Hint (strict := true) "代表元に対する計算結果を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intAddMk]`"
  rw [TextII.intAddMk]
  Hint (strict := true) "同値関係を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.intMkEqOfRel`"
  apply TextII.intMkEqOfRel
  Hint (strict := true) "交差和を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint (strict := true) "計算して終了します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.intAddMk

Conclusion "
### 証明を振り返る
成分ごとに足すと (7, 2) になります。7 + 0 = 2 + 5 なので (5, 0) と同じ類です。結果を標準的な組に直さずに等号を示せます。
"
