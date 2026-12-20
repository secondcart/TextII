import Game.Topics.OrderRelations

World "OrderRelations"
Level 4
Title "正の自然数の整除：推移性"

Introduction "
第10回第19問の整除の推移性を、正の自然数でも示しましょう。二つの仮定からそれぞれ商を取り出すと、どの文字を消去できるでしょうか。
"

/-- 正の自然数の整除：推移性。 -/
Statement : TextII.RelTrans TextII.dvdOrder := by
  Hint "三元と二つの整除条件を導入します。"
  Hint (hidden := true) "入力例　`intro a b c hab hbc`"
  intro a b c hab hbc
  Hint "{b} の値が {a} の値の k 倍と分かります。"
  Hint (hidden := true) "入力例　`rcases {hab} with ⟨k, hk⟩`"
  rcases hab with ⟨k, hk⟩
  Hint "{c} の値が {b} の値の l 倍と分かります。"
  Hint (hidden := true) "入力例　`rcases {hbc} with ⟨l, hl⟩`"
  rcases hbc with ⟨l, hl⟩
  Hint "{b} が {a} の {k} 倍で、{c} が {b} の {l} 倍なら、{c} は {a} の何倍でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨{k} * {l}, ?_⟩`"
  refine ⟨k * l, ?_⟩
  Hint "二つの等式を順に代入します。"
  Hint (hidden := true) "入力例　`rw [{hl}, {hk}]`"
  rw [hl, hk]
  Hint "積の結合律に相当する等式を示します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem TextII.dvdOrderAnti

Conclusion "
### 証明を振り返る
a が b を、b が c を割るとき、二つの整数倍の式をつなげば c は a の倍数です。商を掛けたものが新しい商になります。
"
