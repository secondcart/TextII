import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 9
Title "整数の番号は非負"

Introduction "
第18回では整数に正の番号を付けました。今度は 0 も使います。正の z には `2 * z - 1`、それ以外には `-2 * z` を割り当てると、負の番号が生じないのはなぜでしょうか。
"

/-- 整数の番号は非負。 -/
Statement (z : ℤ) : 0 ≤ TextII.intRankZ z := by
  Hint (strict := true) "正か非正かで分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hz : 0 < {z}`"
  by_cases hz : 0 < z
  Hint "番号付けの定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.intRankZ`"
  unfold TextII.intRankZ
  Hint "正の場合は2z-1です。"
  Hint (hidden := true) "入力例　`rw [ite_eq_left {hz}]`"
  rw [ite_eq_left hz]
  Hint "正の整数は1以上です。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "非正の場合も定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.intRankZ`"
  unfold TextII.intRankZ
  Hint "非正の場合は-2zです。"
  Hint (hidden := true) "入力例　`rw [ite_eq_right {hz}]`"
  rw [ite_eq_right hz]
  Hint "非正の整数の符号を変えると非負です。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewDefinition TextII.intRankZ
NewTheorem TextII.countableIffFiniteOrCountablyInfinite

Conclusion "
### 証明を振り返る
正の整数は 1 以上なので、その 2 倍から 1 を引いても正です。0 以下なら符号を変えて 2 倍すれば非負です。`0 < z` は整数の比較で判定できます。
"
