import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 11
Title "加法の結果を整数5として表す"

Introduction "
第10問の結果 (7, 2) を、引く分が 0 の組で表し直せますか。和を計算する段階と、同じ類だと確かめる段階を区別しましょう。
"

/-- 加法の結果を整数5として表す。 -/
Statement : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  Hint "第10問の等式で左辺の和を置き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.intAddMk]`"
  rw [TextII.intAddMk]
  Hint "二つの類を比較するには第5問が使えます。"
  Hint (hidden := true) "入力例　`apply TextII.intMkEqOfRel`"
  apply TextII.intMkEqOfRel
  Hint "(7, 2) と (5, 0) の交差和を書きます。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint "7 + 0 と 2 + 5 が一致するか計算しましょう。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.intAddMk

Conclusion "
### 証明を振り返る
(7, 2) と (5, 0) は 7 + 0 = 2 + 5 を満たします。代表元を替えて、2 と 3 の和を 5 と読めました。
"
