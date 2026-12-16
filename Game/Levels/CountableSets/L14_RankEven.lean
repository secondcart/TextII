import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 14
Title "偶数番号の原像"

Introduction "
正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

途中で `¬0 < -↑(k / 2)` が分かると、どの条件に使えるでしょうか。
"

/-- 偶数番号の原像。 -/
Statement (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  Hint (strict := true) "商は非負なのでその負数は非正です。途中で使う `¬0 < -↑({k} / 2)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hz : ¬ 0 < -(({k} / 2 : ℕ) : ℤ) := by omega`"
  have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega
  Hint (strict := true) "整数への変換の等式を得ます。途中で使う `↑(TextII.intRank (-↑({k} / 2))) = TextII.intRankZ (-↑({k} / 2))` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.intRankCast (-(({k} / 2 : ℕ) : ℤ))`"
  have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))
  Hint (strict := true) "非正整数の番号は-2倍です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRankZ, ite_eq_right {hz}] at {h}`"
  rw [TextII.intRankZ, ite_eq_right hz] at h
  Hint (strict := true) "余り0の条件から番号がkになることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.intRankInj

Conclusion "
### 証明を振り返る
偶数番号 k = 2m には −m が対応します。k = 0 の場合も −m = 0 となり、同じ式で扱えます。
"
