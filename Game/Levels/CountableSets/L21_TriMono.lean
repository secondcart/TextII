import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 21
Title "三角数の単調性"

Introduction "
三角数 T(n) は 0 から n までの和です。T(n+1) = T(n) + (n+1) という再帰式を使い、次の対角線の開始位置を調べます。

隣り合う自然数の比較に帰着します。
"

/-- 三角数の単調性。 -/
Statement : Monotone TextII.tri := by
  Hint (strict := true) "隣り合う自然数の比較に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply monotone_nat_of_le_succ`"
  apply monotone_nat_of_le_succ
  Hint (strict := true) "任意の段階を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro n`"
  intro n
  Hint (strict := true) "再帰定義を一段展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change TextII.tri {n} ≤ TextII.tri {n} + ({n} + 1)`"
  change TextII.tri n ≤ TextII.tri n + (n + 1)
  Hint (strict := true) "自然数の加法によって値は減りません。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewDefinition Monotone
NewTheorem monotone_nat_of_le_succ TextII.triTwice

Conclusion "
### 証明を振り返る
三角数は次の段階で正の数を足して得られます。したがって添字が増えても値が減ることはなく、異なる対角線の開始位置を比較できます。
"
