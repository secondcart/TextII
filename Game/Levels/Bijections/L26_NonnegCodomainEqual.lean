import Game.Topics.Bijections

World "Bijections"
Level 26
Title "非負実数を終域とする平方写像の値"

Introduction "第13ワールドの squareToNonneg は終域だけを非負実数に変更した写像です。"

/-- 非負実数を終域とする平方写像の値。 -/
Statement : TextII.squareToNonneg 1 = TextII.squareToNonneg (-1) := by
  Hint "非負実数という部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "前に証明した通常の平方の等号を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.squareEqualValues`。変数名は画面に合わせてください。"
  exact TextII.squareEqualValues


Conclusion "終域を変更しても、1 と -1 の出力の一致は変わりません。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 非負実数という部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n2. 得られた証明を現在の結論に適用する。 前に証明した通常の平方の等号を利用します。 Lean：`exact TextII.squareEqualValues`"
