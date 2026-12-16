import Game.Topics.Bijections

World "Bijections"
Level 25
Title "演習14.4(1)-B：整数の二倍は全射でない"

Introduction "同じ二倍の式でも、実数上と整数上では全射性が異なります。"

/-- 演習14.4(1)-B：整数の二倍は全射でない。 -/
Statement : ¬ Function.Surjective TextII.doubleInt := by
  Hint "全射だと仮定します。"
  Hint (hidden := true) "入力例：`intro hf`。変数名は画面に合わせてください。"
  intro hf
  Hint "出力 1 を選び、その入力 n が存在すると仮定します。"
  Hint (hidden := true) "入力例：`rcases hf 1 with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases hf 1 with ⟨n, hn⟩
  Hint "二倍写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change 2 * n = 1 at hn`。変数名は画面に合わせてください。"
  change 2 * n = 1 at hn
  Hint "整数の二倍は 1 にはなれません。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


Conclusion "整数の二倍写像は単射ですが全射ではありません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全射だと仮定します。 Lean：`intro hf`\n2. 仮定を分解し、必要な証人や条件を取り出す。 出力 1 を選び、その入力 n が存在すると仮定します。 Lean：`rcases hf 1 with ⟨n, hn⟩`\n3. 定義上等しい具体的な式に読み替える。 二倍写像の定義を展開します。 Lean：`change 2 * n = 1 at hn`\n4. 整数・自然数の線形算術を確認する。 整数の二倍は 1 にはなれません。 Lean：`omega`"
