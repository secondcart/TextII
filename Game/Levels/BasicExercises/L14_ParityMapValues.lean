import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 14
Title "奇数と偶数への振り分け"

Introduction "
正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

まず具体的な計算規則を確認します。
"

/-- 奇数と偶数への振り分け。 -/
Statement (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  Hint (strict := true) "二つの値を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "奇数への振り分けは定義通りです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl
  Hint (strict := true) "偶数への振り分けも定義通りです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.parityMap
NewTheorem TextII.parityValuePos

Conclusion "
### 証明を振り返る
正の自然数 n に対して false には 2n − 1、true には 2n を割り当てます。真理値によって同じ番号から奇数と偶数を一つずつ作れます。
"
