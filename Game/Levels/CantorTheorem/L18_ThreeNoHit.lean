import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 18
Title "三元集合の対角集合はどの行とも異なる"

Introduction "
第17問の表を書き換えても、対角集合が表に現れないという結論は変わるでしょうか。

今度は行番号 `x` を固定したまま、表の大きさに依存しない理由を探してください。
"

/-- 三元集合の対角集合はどの行とも異なる。 -/
Statement (x : TextII.CantorThree) : TextII.cantorDiagonal TextII.cantorThreeMap ≠ TextII.cantorThreeMap x := by
  Hint "第6問で使った写像と行番号に、この表と {x} を代入しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.cantorDiagonalNe TextII.cantorThreeMap {x}`"
  exact TextII.cantorDiagonalNe TextII.cantorThreeMap x

NewTheorem TextII.cantorThreeDiagonal

Conclusion "
### 証明を振り返る
`x` の行が `x` を含む条件と、対角集合が `x` を含む条件は互いに否定の関係です。どの表にも当てはまる第6問を使えば、三行を個別に計算する必要はありません。
"
