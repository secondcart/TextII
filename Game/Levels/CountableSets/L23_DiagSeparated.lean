import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 23
Title "異なる対角線の番号は重ならない"

Introduction "異なる対角線の番号は重ならない。各段階で仮定とゴールの対応を確認しましょう。"

/-- 異なる対角線の番号は重ならない。 -/
Statement (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  Hint "次の対角線の開始番号を単調性で比較します。"
  have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)
  Hint "三角数の再帰定義を展開します。"
  change TextII.tri (a + b) + (a + b + 1) ≤ TextII.tri (c + d) at ht
  Hint "番号付けの定義を展開します。"
  change TextII.tri (a + b) + a < TextII.tri (c + d) + c
  Hint "前の対角線の最後は次の対角線の開始より小さいです。"
  omega


Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
