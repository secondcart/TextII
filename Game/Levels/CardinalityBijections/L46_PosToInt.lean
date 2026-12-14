import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 46
Title "演習18.5-A：正の自然数から整数への単射"

Introduction "第4回で導入した PosNat を再利用します。自然数を整数へ変換しても異なる値は同一視されません。"

/-- 演習18.5-A：正の自然数から整数への単射。 -/
Statement : Function.Injective TextII.posToInt := by
  Hint "二つの入力の整数としての値が等しいと仮定します。"
  intro a b hab
  Hint "部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "整数への型変換を明示します。"
  change (a.val : ℤ) = (b.val : ℤ) at hab
  Hint "整数への変換で自然数の値の情報が失われないことを使います。"
  omega

NewTheorem TextII.sizeLTIffCardLT
NewDefinition TextII.posToInt

Conclusion "ここで証明した内容を次の問題でも利用します。"
