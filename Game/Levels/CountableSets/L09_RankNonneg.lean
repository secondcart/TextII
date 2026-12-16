import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 9
Title "整数の番号は非負"

Introduction "
正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

式を整理して `0 ≤ if 0 < z then 2 * z - 1 else -2 * z` という形で考えてみましょう。
"

/-- 整数の番号は非負。 -/
Statement (z : ℤ) : 0 ≤ TextII.intRankZ z := by
  Hint (strict := true) "正か非正かで分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hz : 0 < {z}`"
  by_cases hz : 0 < z
  Hint (strict := true) "番号付けの定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.intRankZ`"
  unfold TextII.intRankZ
  Hint (strict := true) "正の場合は2z-1です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [ite_eq_left {hz}]`"
  rw [ite_eq_left hz]
  Hint (strict := true) "正の整数は1以上です。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "非正の場合も定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.intRankZ`"
  unfold TextII.intRankZ
  Hint (strict := true) "非正の場合は-2zです。"
  Hint (hidden := true) (strict := true) "入力例　`rw [ite_eq_right {hz}]`"
  rw [ite_eq_right hz]
  Hint (strict := true) "非正の整数の符号を変えると非負です。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewDefinition TextII.intRankZ
NewTheorem TextII.countableIffFiniteOrCountablyInfinite

Conclusion "
### 証明を振り返る
正の z には 2z − 1、それ以外には −2z を割り当てます。前者は 1 以上、後者は 0 以上なので負の番号は現れません。
"
