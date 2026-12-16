import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 34
Title "商型上の整数の乗法"

Introduction "
整数の演算を代表元の組で計算します。右辺と成分ごとに一致しなくても、同じ差を表していれば商型では等しくなります。

代表元は異なっても同値類は一致します。結果は整数−3です。
"

/-- 商型上の整数の乗法。 -/
Statement : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3) := by
  Hint (strict := true) "代表元上の乗法を計算します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)`"
  change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)
  Hint (strict := true) "同値類の等号を代表元の関係に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint (strict := true) "同値関係の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 11 + 3 = 14 + 0`"
  change 11 + 3 = 14 + 0
  Hint (strict := true) "自然数の計算を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.intAddExercise

Conclusion "
### 紙の証明
差の積を展開すると、代表元は (2×4+3×1,2×1+3×4) = (11,14) となる。(0,3) との交差和はどちらも 14 なので、商型では −3 を表す元に一致する。
"
