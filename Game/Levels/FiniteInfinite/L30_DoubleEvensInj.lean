import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 30
Title "例17.7：正の偶数への写像は単射"

Introduction "二重の部分型の値を取り出し、自然数の二倍の等号から入力の等号を示します。"

/-- 例17.7：正の偶数への写像は単射。 -/
Statement : Function.Injective TextII.doubleToEvens := by
  Hint "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "等号の両辺から元の自然数を取り出します。"
  Hint (hidden := true) "入力例：`have heq : 2 * a.val = 2 * b.val := congrArg (fun y : TextII.positiveEvens => y.val.val) hab`。変数名は画面に合わせてください。"
  have heq : 2 * a.val = 2 * b.val := congrArg (fun y : TextII.positiveEvens => y.val.val) hab
  Hint "正の自然数の等号を通常の自然数の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "値の等号を明示します。"
  Hint (hidden := true) "入力例：`change a.val = b.val`。変数名は画面に合わせてください。"
  change a.val = b.val
  Hint "二倍の等号から元の値の等号が従います。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


Conclusion "二倍しても入力の区別は失われません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの入力と出力の等号を取ります。 Lean：`intro a b hab`\n2. 後で利用する中間結果を証明する。 等号の両辺から元の自然数を取り出します。 Lean：`have heq : 2 * a.val = 2 * b.val := congrArg (fun y : TextII.positiveEvens => y.val.val) hab`\n3. 結論を導く定理の前提を新たな目標とする。 正の自然数の等号を通常の自然数の等号に帰着します。 Lean：`apply Subtype.ext`\n4. 定義上等しい具体的な式に読み替える。 値の等号を明示します。 Lean：`change a.val = b.val`\n5. 整数・自然数の線形算術を確認する。 二倍の等号から元の値の等号が従います。 Lean：`omega`"
