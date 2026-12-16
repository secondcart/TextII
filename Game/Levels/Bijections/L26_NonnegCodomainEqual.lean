import Game.Topics.Bijections

World "Bijections"
Level 26
Title "非負実数を終域とする平方写像の値"

Introduction "
平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

第13ワールドの squareToNonneg は終域だけを非負実数に変更した写像です。
"

/-- 非負実数を終域とする平方写像の値。 -/
Statement : TextII.squareToNonneg 1 = TextII.squareToNonneg (-1) := by
  Hint (strict := true) "非負実数という部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "前に証明した通常の平方の等号を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.squareEqualValues`"
  exact TextII.squareEqualValues

Conclusion "
### 証明を振り返る
終域だけを非負実数に制限しても、1 と −1 は同じ値に写ります。出力に付く非負性の証明は二つの数値を区別しません。
"
