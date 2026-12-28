import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 14
Title "奇数と偶数への振り分け"

Introduction "
第13問で番号が正だと分かったので、番号とその証明を組にして `TextII.PosNat` の元を作れます。`TextII.parityMap` の出力から `.val` を取り出すと、ビットごとにどの式が現れますか。
"

/-- 奇数と偶数への振り分け。 -/
Statement (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  Hint "ビットごとの二つの計算に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "`false` を渡すと、正である証明を除いた値は定義から決まります。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "`true` の場合も定義の計算だけで両辺が一致します。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.parityMap
NewTheorem TextII.parityValuePos

Conclusion "
### 証明を振り返る
`(n, false)` の番号は `2 * n.val - 1`、`(n, true)` の番号は `2 * n.val` です。`.val` で数の部分を見ると、第13問で扱った計算規則がそのまま現れます。
"
