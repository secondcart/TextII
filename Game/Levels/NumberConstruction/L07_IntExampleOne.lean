import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 7
Title "整数2の二つの表現"

Introduction "
一つの整数を表す組は何通りもあります。組を取り替えても同じ結果になることを交差和で確かめてから、商型の等号に移ります。

代表元の同値性に帰着します。
"

/-- 整数2の二つの表現。 -/
Statement : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  Hint (strict := true) "代表元の同値性に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.intMkEqOfRel`"
  apply TextII.intMkEqOfRel
  Hint (strict := true) "既に証明した具体例を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.intPairExample`"
  exact TextII.intPairExample

NewTheorem TextII.intRelOfMkEq

Conclusion "
### 紙の証明
3−1 と 5−3 はともに 2 を表す。定義に戻ると、第一の左成分と第二の右成分の和は 3+3、残る二成分の和は 1+5 で等しい。よって商型で同じ元となる。
"
