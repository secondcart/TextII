import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 33
Title "商型上の整数の加法"

Introduction "
整数の演算を代表元の組で計算します。右辺と成分ごとに一致しなくても、同じ差を表していれば商型では等しくなります。

第26ワールドの MyInt と intAdd を再利用します。結果は整数0です。
"

/-- 商型上の整数の加法。 -/
Statement : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0) := by
  Hint (strict := true) "代表元上の加法を計算します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)`"
  change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)
  Hint (strict := true) "同値類の等号を代表元の関係に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint (strict := true) "整数の同値関係を自然数の等号に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`change 6 + 0 = 6 + 0`"
  change 6 + 0 = 6 + 0
  Hint (strict := true) "数値を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.russellImpossible

Conclusion "
### 紙の証明
代表元の対応する成分どうしを加えると (1+5,4+2) = (6,6) を得る。両成分が等しいので差は 0 である。実際に (0,0) との交差和はともに 6 なので同じ整数を表す。
"
