import Game.Topics.Bijections

World "Bijections"
Level 6
Title "平方写像の二つの値"

Introduction "単射でないことを示す反例を準備します。1 と -1 は異なる入力です。"

/-- 平方写像の二つの値。 -/
Statement : TextII.squareMap 1 = TextII.squareMap (-1) := by
  Hint "二つの平方写像の値を平方の式に展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.squareMap`。変数名は画面に合わせてください。"
  unfold TextII.squareMap
  Hint "1 と -1 の平方が等しいことを確認します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num


Conclusion "次の問題でこの等式を単射性の仮定に適用します。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 二つの平方写像の値を平方の式に展開します。 Lean：`unfold TextII.squareMap`\n2. 具体的な数値を計算する。 1 と -1 の平方が等しいことを確認します。 Lean：`norm_num`"
