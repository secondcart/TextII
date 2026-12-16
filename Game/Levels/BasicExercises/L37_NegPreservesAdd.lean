import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 37
Title "符号反転は加法を保つ"

Introduction "
符号を反転すると、もう一度反転して元に戻せます。加法と順序については各々の定義に従って保存されるかを調べてください。

加法を保つことを証明します。逆写像も同じ写像なので加法を保ちます。
"

/-- 符号反転は加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.negEquiv := by
  Hint (strict := true) "二つの整数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro m n`"
  intro m n
  Hint (strict := true) "符号反転の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change -({m} + {n}) = -{m} + -{n}`"
  change -(m + n) = -m + -n
  Hint (strict := true) "整数の演算の性質を使います。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTheorem TextII.negEquivBijective

Conclusion "
### 紙の証明
m+n と (−m)+(−n) の和を取る。整数の和の順序を入れ替えれば、m と −m、n と −n が相殺して 0 になる。したがって (−m)+(−n) は m+n の加法逆元である。
"
