import Game.Topics.Maps

World "Maps"
Level 7
Title "二元集合間の写像は四つ"

Introduction "
二つの入力の出力はそれぞれ0または1です。組合せは (0,0)、(0,1)、(1,0)、(1,1) の四つです。
"

/-- 二元集合間の写像は四つ。 -/
Statement : Fintype.card (Fin 2 → Fin 2) = 4 := by
  Hint (strict := true) "先ほどの一般公式に2と2を与えます。2の二乗は計算すると4です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.finiteMapCard 2 2`"
  exact TextII.finiteMapCard 2 2

NewTheorem TextII.finiteMapCard

Conclusion "
### 証明を振り返る
二つの入力のそれぞれに二通りの値を指定できます。同じ値を二度選ぶ定値写像も含めると、全部で四通りです。
"
