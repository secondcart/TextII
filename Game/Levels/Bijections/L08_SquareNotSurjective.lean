import Game.Topics.Bijections

World "Bijections"
Level 8
Title "平方写像は全射でない"

Introduction "終域は実数全体ですが、平方写像の像は非負の実数です。"

/-- 平方写像は全射でない。 -/
Statement : ¬ Function.Surjective TextII.squareMap := by
  Hint "平方写像が全射だと仮定します。"
  Hint (hidden := true) "入力例：`intro hf`。変数名は画面に合わせてください。"
  intro hf
  Hint "出力 -1 を選び、それに対応する入力 x と等号 hx を取り出します。"
  Hint (hidden := true) "入力例：`rcases hf (-1) with ⟨x, hx⟩`。変数名は画面に合わせてください。"
  rcases hf (-1) with ⟨x, hx⟩
  Hint "平方写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change x ^ 2 = -1 at hx`。変数名は画面に合わせてください。"
  change x ^ 2 = -1 at hx
  Hint (strict := true) "平方は非負であることを追加します。"
  Hint (hidden := true) "入力例：`have hn : 0 ≤ x ^ 2 := sq_nonneg x`。変数名は画面に合わせてください。"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "x の平方が -1 であることと非負性は矛盾します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith


Conclusion "非全射性の証明には、到達できない終域の元を一つ選びます。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 平方写像が全射だと仮定します。 Lean：`intro hf`\n2. 仮定を分解し、必要な証人や条件を取り出す。 出力 -1 を選び、それに対応する入力 x と等号 hx を取り出します。 Lean：`rcases hf (-1) with ⟨x, hx⟩`\n3. 定義上等しい具体的な式に読み替える。 平方写像の定義を展開します。 Lean：`change x ^ 2 = -1 at hx`\n4. 後で利用する中間結果を証明する。 平方は非負であることを追加します。 Lean：`have hn : 0 ≤ x ^ 2 := sq_nonneg x`\n5. 線形の等式・不等式から結論を導く。 x の平方が -1 であることと非負性は矛盾します。 Lean：`linarith`"
