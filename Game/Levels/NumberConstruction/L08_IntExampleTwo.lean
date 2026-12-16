import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 8
Title "整数−3の二つの表現"

Introduction "
一つの整数を表す組は何通りもあります。組を取り替えても同じ結果になることを交差和で確かめてから、商型の等号に移ります。

ここで示すのは `TextII.mkInt (0, 3) = TextII.mkInt (2, 5)` です。
"

/-- 整数−3の二つの表現。 -/
Statement : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  Hint (strict := true) "代表元の関係を示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.intMkEqOfRel`"
  apply TextII.intMkEqOfRel
  Hint (strict := true) "交差和を書きます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint (strict := true) "両辺を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.intExampleOne

Conclusion "
### 紙の証明
0−3 と 2−5 はともに −3 を表す。自然数の差を計算する代わりに、交差和 0+5 と 3+2 が等しいことを確かめれば、二つの組の同値性、したがって商型の等号が得られる。
"
