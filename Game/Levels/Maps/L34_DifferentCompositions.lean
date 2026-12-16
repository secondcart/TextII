import Game.Topics.Maps

World "Maps"
Level 34
Title "演習13.6-C：二つの合成写像は異なる"

Introduction "全ての入力で一致することと、一つの反例があることを使い分けます。"

/-- 演習13.6-C：二つの合成写像は異なる。表示された命題を証明してください。 -/
Statement : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  Hint "二つの写像が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "入力0に対する出力の等号を取り出します。"
  Hint (hidden := true) "入力例：`have hv := congrArg (fun k : ℝ → ℝ => k 0) h`。変数名は画面に合わせてください。"
  have hv := congrArg (fun k : ℝ → ℝ => k 0) h
  Hint "定義を展開して具体的な等号にします。"
  Hint (hidden := true) "入力例：`change 2 * (0 : ℝ) + 1 = 2 * (0 + 1) at hv`。変数名は画面に合わせてください。"
  change 2 * (0 : ℝ) + 1 = 2 * (0 + 1) at hv
  Hint "1と2の等号は成立しないので矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at hv`。変数名は画面に合わせてください。"
  norm_num at hv

NewTheorem TextII.doubleAfterAdd TextII.differentCompositions

Conclusion "写像の章の総仕上げです。次は単射・全射・全単射を学びます。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの写像が等しいと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 入力0に対する出力の等号を取り出します。 Lean：`have hv := congrArg (fun k : ℝ → ℝ => k 0) h`\n3. 定義上等しい具体的な式に読み替える。 定義を展開して具体的な等号にします。 Lean：`change 2 * (0 : ℝ) + 1 = 2 * (0 + 1) at hv`\n4. 具体的な数値を計算する。 1と2の等号は成立しないので矛盾です。 Lean：`norm_num at hv`"
