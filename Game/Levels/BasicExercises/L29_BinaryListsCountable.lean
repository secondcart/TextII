import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 29
Title "具体的な符号化による可算性"

Introduction "
有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

可算性には自然数への単射で十分です。この符号化の全射性までは証明しません。
"

/-- 具体的な符号化による可算性。 -/
Statement : Countable (List Bool) := by
  Hint (strict := true) "自然数への単射から定義域の可算性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.binaryCodeInj.countable`"
  exact TextII.binaryCodeInj.countable

NewTheorem TextII.binaryCodeInj

Conclusion "
### 紙の証明
空列とそれ以外の列が区別でき、空でない列では番号から先頭のビットと残りの列の番号を復元できる。したがって符号化は自然数への単射となるので、有限二値列の全体は可算である。
"
