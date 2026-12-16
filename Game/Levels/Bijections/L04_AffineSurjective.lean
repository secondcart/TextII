import Game.Topics.Bijections

World "Bijections"
Level 4
Title "一次写像は全射"

Introduction "出力 y を指定されたとき、どの入力から y に到達するかを考えます。"

/-- 一次写像は全射。 -/
Statement : Function.Surjective TextII.affine := by
  Hint "任意の出力 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "2x+1=y を x について解き、証人を (y-1)/2 と選びます。"
  Hint (hidden := true) "入力例：`refine ⟨(y - 1) / 2, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨(y - 1) / 2, ?_⟩
  Hint "affine の定義を展開します。"
  Hint (hidden := true) "入力例：`change 2 * ((y - 1) / 2) + 1 = y`。変数名は画面に合わせてください。"
  change 2 * ((y - 1) / 2) + 1 = y
  Hint "選んだ証人が実際に y を与えることを計算で確認します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring


Conclusion "証人を選ぶことが全射性の証明の中心です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の出力 y を取ります。 Lean：`intro y`\n2. 現在のゴールに対応する証明操作を行う。 2x+1=y を x について解き、証人を (y-1)/2 と選びます。 Lean：`refine ⟨(y - 1) / 2, ?_⟩`\n3. 定義上等しい具体的な式に読み替える。 affine の定義を展開します。 Lean：`change 2 * ((y - 1) / 2) + 1 = y`\n4. 環の演算規則で多項式の等式を確認する。 選んだ証人が実際に y を与えることを計算で確認します。 Lean：`ring`"
