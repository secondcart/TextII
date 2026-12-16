import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 13
Title "自然数への番号付けは単射"

Introduction "
正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

途中で `↑(TextII.intRank a) = ↑(TextII.intRank b)` が分かると、どの条件に使えるでしょうか。
"

/-- 自然数への番号付けは単射。 -/
Statement : Function.Injective TextII.intRank := by
  Hint (strict := true) "自然数としての番号が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "等号の両辺を整数に変換します。途中で使う `↑(TextII.intRank {a}) = ↑(TextII.intRank {b})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h := congrArg (fun n : ℕ => (n : ℤ)) {hab}`"
  have h := congrArg (fun n : ℕ => (n : ℤ)) hab
  Hint (strict := true) "整数の番号付けの等号に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRankCast {a}, TextII.intRankCast {b}] at {h}`"
  rw [TextII.intRankCast a, TextII.intRankCast b] at h
  Hint (strict := true) "整数の番号付けの単射性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.intRankZInj {h}`"
  exact TextII.intRankZInj h

NewTheorem TextII.intRankZInj

Conclusion "
### 証明を振り返る
自然数としての番号が一致すれば、整数に戻した番号も一致します。整数値で確かめた単射性から元の整数が等しいと分かります。
"
