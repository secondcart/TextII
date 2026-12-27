import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 15
Title "商型上の乗法の計算"

Introduction "
第14問によって乗法も商型に移せます。2 と −3 を掛けるとき、組のどちらの成分が大きくなりますか。
"

/-- 商型上の乗法の計算。 -/
Statement : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9) := by
  Hint "(3, 1) と (0, 3) の積の成分を計算します。右辺の組を得るのに代表元の交換は必要でしょうか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.intMul
NewTheorem TextII.intMulRespect

Conclusion "
### 証明を振り返る
足す分は 3 × 0 + 1 × 3 = 3、引く分は 3 × 3 + 1 × 0 = 9 です。(3, 9) は期待どおり −6 を表します。
"
