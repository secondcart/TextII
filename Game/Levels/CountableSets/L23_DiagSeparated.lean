import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 23
Title "異なる対角線の番号は重ならない"

Introduction "
組 (a,b) を a+b が同じ対角線にまとめます。その行の先頭番号は T(a+b)、行内の位置は a です。

途中で `TextII.tri (a + b + 1) ≤ TextII.tri (c + d)` が分かると、どの条件に使えるでしょうか。
"

/-- 異なる対角線の番号は重ならない。 -/
Statement (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  Hint (strict := true) "次の対角線の開始番号を単調性で比較します。"
  Hint (hidden := true) (strict := true) "入力例　`have ht : TextII.tri ({a} + {b} + 1) ≤ TextII.tri ({c} + {d}) := TextII.triMono (by omega)`"
  have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)
  Hint (strict := true) "三角数の再帰定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.tri] at {ht}`"
  rw [TextII.tri] at ht
  Hint (strict := true) "番号付けの定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.diagCode]`"
  simp only [TextII.diagCode]
  Hint (strict := true) "前の対角線の最後は次の対角線の開始より小さいです。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

Conclusion "
### 証明を振り返る
和が n の対角線では最初の番号に高々 n を加えます。次の対角線は n + 1 だけ先から始まるため、異なる対角線の範囲は重なりません。
"
