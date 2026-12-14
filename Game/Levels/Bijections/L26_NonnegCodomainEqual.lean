import Game.Topics.Bijections

World "Bijections"
Level 26
Title "非負実数を終域とする平方写像の値"

Introduction "第13ワールドの squareToNonneg は終域だけを非負実数に変更した写像です。"

/-- 非負実数を終域とする平方写像の値。 -/
Statement : TextII.squareToNonneg 1 = TextII.squareToNonneg (-1) := by
  Hint "非負実数という部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "前に証明した通常の平方の等号を利用します。"
  exact TextII.squareEqualValues


Conclusion "終域を変更しても、1 と -1 の出力の一致は変わりません。"
