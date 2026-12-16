import Game.Topics.OrderRelations

World "OrderRelations"
Level 4
Title "正の自然数の整除：推移性"

Introduction "
半順序の三条件は反射性、反対称性、推移性です。整除では符号が違う反例を避けるために正の自然数を使います。

第10回の整除の推移性と同じ構造です。
"

/-- 正の自然数の整除：推移性。 -/
Statement : TextII.RelTrans TextII.dvdOrder := by
  Hint (strict := true) "三元と二つの整除条件を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b c hab hbc`"
  intro a b c hab hbc
  Hint (strict := true) "{b} の値が {a} の値の k 倍と分かります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hab} with ⟨k, hk⟩`"
  rcases hab with ⟨k, hk⟩
  Hint (strict := true) "{c} の値が {b} の値の l 倍と分かります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hbc} with ⟨l, hl⟩`"
  rcases hbc with ⟨l, hl⟩
  Hint (strict := true) "新たな証人を {k} と {l} の積にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{k} * {l}, ?_⟩`"
  refine ⟨k * l, ?_⟩
  Hint (strict := true) "二つの等式を順に代入します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hl}, {hk}]`"
  rw [hl, hk]
  Hint (strict := true) "積の結合律に相当する等式を示します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTheorem TextII.dvdOrderAnti

Conclusion "
### 証明を振り返る
a が b を、b が c を割るとき、二つの整数倍の式をつなげば c は a の倍数です。商を掛けたものが新しい商になります。
"
