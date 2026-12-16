import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 10
Title "整数の番号付けの具体例"

Introduction "
正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

まず手で候補を挙げてから、有限個の計算で予想を確かめます。
"

/-- 整数の番号付けの具体例。 -/
Statement : TextII.intRank (-2) = 4 := by
  Hint (strict := true) "定義を実際に計算して確認します。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

NewDefinition TextII.intRank
NewTheorem TextII.intRankNonneg

Conclusion "
### 証明を振り返る
−2 は正でない側の規則を使うので、番号は −2 × (−2) = 4 です。負の整数には正の偶数番号が割り当てられます。
"
