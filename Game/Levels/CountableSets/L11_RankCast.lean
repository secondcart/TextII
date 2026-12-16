import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 11
Title "番号を整数に戻す"

Introduction "番号を整数に戻す。各段階で仮定とゴールの対応を確認しましょう。"

/-- 番号を整数に戻す。 -/
Statement (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  Hint "自然数への変換を展開します。"
  Hint (hidden := true) "入力例：`change ((TextII.intRankZ z).toNat : ℤ) = TextII.intRankZ z`。変数名は画面に合わせてください。"
  change ((TextII.intRankZ z).toNat : ℤ) = TextII.intRankZ z
  Hint "非負性があるので整数に戻しても値が変わりません。"
  Hint (hidden := true) "入力例：`exact Int.toNat_of_nonneg (TextII.intRankNonneg z)`。変数名は画面に合わせてください。"
  exact Int.toNat_of_nonneg (TextII.intRankNonneg z)


Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 自然数への変換を展開します。 Lean：`change ((TextII.intRankZ z).toNat : ℤ) = TextII.intRankZ z`\n2. 得られた証明を現在の結論に適用する。 非負性があるので整数に戻しても値が変わりません。 Lean：`exact Int.toNat_of_nonneg (TextII.intRankNonneg z)`"
