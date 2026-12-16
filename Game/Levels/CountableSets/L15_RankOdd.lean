import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 15
Title "奇数番号の原像"

Introduction "
正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

途中で `0 < ↑(k / 2) + 1` が分かると、どの条件に使えるでしょうか。
"

/-- 奇数番号の原像。 -/
Statement (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  Hint (strict := true) "商に1を加えると正です。途中で使う `0 < ↑({k} / 2) + 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hz : 0 < (({k} / 2 : ℕ) : ℤ) + 1 := by omega`"
  have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega
  Hint (strict := true) "整数への変換の等式を得ます。途中で使う `↑(TextII.intRank (↑({k} / 2) + 1)) = TextII.intRankZ (↑({k} / 2) + 1)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.intRankCast ((({k} / 2 : ℕ) : ℤ) + 1)`"
  have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)
  Hint (strict := true) "正整数の番号は2倍して1を引いた値です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRankZ, ite_eq_left {hz}] at {h}`"
  rw [TextII.intRankZ, ite_eq_left hz] at h
  Hint (strict := true) "余りが1なので番号はkに一致します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.intRankEven

Conclusion "
### 証明を振り返る
奇数番号 k = 2m + 1 には正の整数 m + 1 が対応します。実際に 2(m + 1) − 1 を計算すると k に戻ります。
"
