import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 11
Title "番号を整数に戻す"

Introduction "
`Int.toNat` は負の値を 0 にします。それでも `TextII.intRank` の結果を整数に戻すと、第9問の式が復元できるのはなぜでしょうか。
"

/-- 番号を整数に戻す。 -/
Statement (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  Hint "自然数への変換を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.intRank`"
  unfold TextII.intRank
  Hint "非負性があるので整数に戻しても値が変わりません。"
  Hint (hidden := true) "入力例　`exact Int.toNat_of_nonneg (TextII.intRankNonneg {z})`"
  exact Int.toNat_of_nonneg (TextII.intRankNonneg z)

Conclusion "
### 証明を振り返る
整数の番号が非負であることを第9問で示しました。そこで `Int.toNat_of_nonneg` を使えます。画面の `↑(TextII.intRank z)` は自然数の番号を整数に戻した値です。
"
