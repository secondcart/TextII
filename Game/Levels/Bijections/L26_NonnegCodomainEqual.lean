import Game.Topics.Bijections

World "Bijections"
Level 26
Title "非負実数を終域とする平方写像の値"

Introduction "
第13回で作った `TextII.squareToNonneg` は、入力を実数のままにして終域だけを非負実数に替えた平方写像です。第6問の等式は、出力に非負性の証明が付いても成り立つでしょうか。
"

/-- 非負実数を終域とする平方写像の値。 -/
Statement : TextII.squareToNonneg 1 = TextII.squareToNonneg (-1) := by
  Hint "非負実数という部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "前に証明した通常の平方の等号を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.squareEqualValues`"
  exact TextII.squareEqualValues

Conclusion "
### 証明を振り返る
終域だけを非負実数に制限しても、1 と −1 は同じ値に写ります。出力に付く非負性の証明は二つの数値を区別しません。
"
