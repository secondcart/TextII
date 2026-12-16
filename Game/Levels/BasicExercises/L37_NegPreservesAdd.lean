import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 37
Title "演習28.11-C：符号反転は加法を保つ"

Introduction "加法を保つことを証明します。逆写像も同じ写像なので加法を保ちます。"

/-- 演習28.11-C：符号反転は加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.negEquiv := by
  Hint "二つの整数を取ります。"
  Hint (hidden := true) "入力例：`intro m n`。変数名は画面に合わせてください。"
  intro m n
  Hint "符号反転の定義を展開します。"
  Hint (hidden := true) "入力例：`change -(m + n) = -m + -n`。変数名は画面に合わせてください。"
  change -(m + n) = -m + -n
  Hint "整数の演算の性質を使います。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewTheorem TextII.negEquivBijective

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの整数を取ります。 Lean：`intro m n`\n2. 定義上等しい具体的な式に読み替える。 符号反転の定義を展開します。 Lean：`change -(m + n) = -m + -n`\n3. 環の演算規則で多項式の等式を確認する。 整数の演算の性質を使います。 Lean：`ring`"
