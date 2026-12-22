import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 23
Title "異なる対角線の番号は重ならない"

Introduction "
一つの対角線で最も遅い点と、次の対角線の先頭を比べます。成分の和が s なら、第一成分は最大でいくつになりますか。
"

/-- 異なる対角線の番号は重ならない。 -/
Statement (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  Hint (strict := true) "次の対角線の開始番号を単調性で比較します。"
  Hint (hidden := true) (strict := true) "入力例　`have ht : TextII.tri ({a} + {b} + 1) ≤ TextII.tri ({c} + {d}) := TextII.triMono (by omega)`"
  have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)
  Hint "三角数の再帰定義を展開します。"
  Hint (hidden := true) "入力例　`rw [TextII.tri] at {ht}`"
  rw [TextII.tri] at ht
  Hint "番号付けの定義を展開します。"
  Hint (hidden := true) "入力例　`simp only [TextII.diagCode]`"
  simp only [TextII.diagCode]
  Hint "前の対角線の最後は次の対角線の開始より小さいです。"
  Hint (hidden := true) "入力例　`omega`"
  omega

Conclusion "
### 証明を振り返る
和が s の対角線の末尾は `T(s) + s`、次の先頭は `T(s) + s + 1` です。それより後の対角線の先頭は第21問によりさらに小さくはならないので、番号は重なりません。
"
