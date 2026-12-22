import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 21
Title "三角数の単調性"

Introduction "
三角数を対角線の開始番号に使うには、後ろの対角線が前に戻らないことが大切です。隣り合う段階を比較するだけで、任意の二段階を比較できるでしょうか。
"

/-- 三角数の単調性。 -/
Statement : Monotone TextII.tri := by
  Hint "自然数上の単調性を、隣り合う二つの値の比較に帰着しましょう。"
  Hint (hidden := true) "入力例　`apply monotone_nat_of_le_succ`"
  apply monotone_nat_of_le_succ
  Hint "任意の段階を取ります。"
  Hint (hidden := true) "入力例　`intro n`"
  intro n
  Hint "後の三角数だけを一段展開して、前の値との関係を見ましょう。"
  Hint (hidden := true) "入力例　`change TextII.tri {n} ≤ TextII.tri {n} + ({n} + 1)`"
  change TextII.tri n ≤ TextII.tri n + (n + 1)
  Hint "自然数の加法によって値は減りません。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewDefinition Monotone
NewTheorem monotone_nat_of_le_succ TextII.triTwice

Conclusion "
### 証明を振り返る
隣に進むと n + 1 を加えるので値は減りません。この比較を繰り返せば、`m ≤ n` のとき `T(m) ≤ T(n)` が従います。これが `Monotone` の意味です。
"
