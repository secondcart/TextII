import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 46
Title "正の自然数から整数への単射"

Introduction "
第17回で扱った正の自然数と、負の数や 0 も含む整数を比べます。正の自然数をそのまま整数に移すと、異なる入力が同じ値になることはありますか。
"

/-- 正の自然数から整数への単射。 -/
Statement : Function.Injective TextII.posToInt := by
  Hint "二つの入力の整数としての値が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "整数への型変換を明示します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) "入力例　`change ({a}.val : ℤ) = ({b}.val : ℤ) at {hab}`"
  change (a.val : ℤ) = (b.val : ℤ) at hab
  Hint "整数への変換で自然数の値の情報が失われないことを使います。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.sizeLTIffCardLT
NewDefinition TextII.posToInt

Conclusion "
### 紙の証明
正の自然数 a と b の整数としての値が等しければ、もとの自然数としての値も等しくなります。部分型の元は値の一致で決まるので、a と b は等しく、この写像は単射です。
"
