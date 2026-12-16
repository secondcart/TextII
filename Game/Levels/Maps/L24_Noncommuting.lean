import Game.Topics.Maps

World "Maps"
Level 24
Title "合成は一般に可換でない"

Introduction "写像が異なることを示すには、値が異なる入力を一つ選べば十分です。"

/-- 合成は一般に可換でない。表示された命題を証明してください。 -/
Statement : TextII.squareMap ∘ TextII.addOne ≠ TextII.addOne ∘ TextII.squareMap := by
  Hint "二つの写像が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "入力1における値の等号を取り出します。"
  Hint (hidden := true) "入力例：`have hval := congrArg (fun k : ℝ → ℝ => k 1) h`。変数名は画面に合わせてください。"
  have hval := congrArg (fun k : ℝ → ℝ => k 1) h
  Hint "合成の定義を展開して具体的な数値の等号にします。"
  Hint (hidden := true) "入力例：`change ((1 : ℝ) + 1) ^ 2 = 1 ^ 2 + 1 at hval`。変数名は画面に合わせてください。"
  change ((1 : ℝ) + 1) ^ 2 = 1 ^ 2 + 1 at hval
  Hint "4と2の等号は矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at hval`。変数名は画面に合わせてください。"
  norm_num at hval

Conclusion "合成は一般に可換ではありません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの写像が等しいと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 入力1における値の等号を取り出します。 Lean：`have hval := congrArg (fun k : ℝ → ℝ => k 1) h`\n3. 定義上等しい具体的な式に読み替える。 合成の定義を展開して具体的な数値の等号にします。 Lean：`change ((1 : ℝ) + 1) ^ 2 = 1 ^ 2 + 1 at hval`\n4. 具体的な数値を計算する。 4と2の等号は矛盾です。 Lean：`norm_num at hval`"
