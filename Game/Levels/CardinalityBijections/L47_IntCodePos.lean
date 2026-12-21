import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 47
Title "符号化の値は正"

Introduction "
第46問の逆向きには、負の整数と 0 にも正の番号を付ける必要があります。`TextII.intCode z` は非負なら `2 * z + 1`、負なら `-2 * z` です。どちらの式でも番号は正ですか。
"

/-- 符号化の値は正。 -/
Statement (z : ℤ) : 0 < TextII.intCode z := by
  Hint (strict := true) "{z} の符号で場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hz : 0 ≤ {z}`"
  by_cases hz : 0 ≤ z
  Hint "非負の場合の条件分岐を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.intCode`"
  unfold TextII.intCode
  Hint "真の分岐を選びます。"
  Hint (hidden := true) "入力例　`rw [ite_eq_left {hz}]`"
  rw [ite_eq_left hz]
  Hint "2z+1 が正であることを示します。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "負の場合の条件分岐を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.intCode`"
  unfold TextII.intCode
  Hint "偽の分岐を選びます。"
  Hint (hidden := true) "入力例　`rw [ite_eq_right {hz}]`"
  rw [ite_eq_right hz]
  Hint "負の整数 {z} に対して -2z は正になります。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.posToIntInj ite_eq_left ite_eq_right
NewDefinition TextII.intCode

Conclusion "
### 紙の証明
z が非負なら 2z + 1 は 1 以上です。負なら −2z は正です。特に 0 にも正の番号が付きます。ここでの `by_cases` は整数の大小を判定できることを使います。
"
