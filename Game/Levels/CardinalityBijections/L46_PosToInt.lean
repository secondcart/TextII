import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 46
Title "正の自然数から整数への単射"

Introduction "
第4回で導入した PosNat を再利用します。自然数を整数へ変換しても異なる値は同一視されません。
"

/-- 正の自然数から整数への単射。 -/
Statement : Function.Injective TextII.posToInt := by
  Hint (strict := true) "二つの入力の整数としての値が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "整数への型変換を明示します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change ({a}.val : ℤ) = ({b}.val : ℤ) at {hab}`"
  change (a.val : ℤ) = (b.val : ℤ) at hab
  Hint (strict := true) "整数への変換で自然数の値の情報が失われないことを使います。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.sizeLTIffCardLT
NewDefinition TextII.posToInt

Conclusion "
### 紙の証明
二つの正の自然数が整数として等しいなら、元の自然数としても等しい。正であることの証明は元の区別に影響しないから、正の自然数としても等しい。したがってこの写像は単射である。
"
