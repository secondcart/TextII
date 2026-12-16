import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 11
Title "番号を整数に戻す"

Introduction "
正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

式を整理して `↑(TextII.intRankZ z).toNat = TextII.intRankZ z` という形で考えてみましょう。
"

/-- 番号を整数に戻す。 -/
Statement (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  Hint (strict := true) "自然数への変換を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.intRank`"
  unfold TextII.intRank
  Hint (strict := true) "非負性があるので整数に戻しても値が変わりません。"
  Hint (hidden := true) (strict := true) "入力例　`exact Int.toNat_of_nonneg (TextII.intRankNonneg {z})`"
  exact Int.toNat_of_nonneg (TextII.intRankNonneg z)

Conclusion "
### 証明を振り返る
もとの整数の番号は非負です。したがって自然数に変換してから整数に戻しても、元の番号の値がそのまま残ります。
"
