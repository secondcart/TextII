import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 11
Title "番号を整数に戻す"

Introduction "番号を整数に戻す。各段階で仮定とゴールの対応を確認しましょう。"

/-- 番号を整数に戻す。 -/
Statement (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  Hint "自然数への変換を展開します。"
  change ((TextII.intRankZ z).toNat : ℤ) = TextII.intRankZ z
  Hint "非負性があるので整数に戻しても値が変わりません。"
  exact Int.toNat_of_nonneg (TextII.intRankNonneg z)


Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
