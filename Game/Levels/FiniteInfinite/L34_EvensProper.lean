import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 34
Title "正の偶数全体は真部分集合"

Introduction "1が正の自然数でありながら正の偶数でないことを使います。"

/-- 正の偶数全体は真部分集合。 -/
Statement : TextII.positiveEvens ≠ Set.univ := by
  Hint "等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "1が正の偶数でないという定理を使います。"
  Hint (hidden := true) "入力例：`apply TextII.oneNotPositiveEven`。変数名は画面に合わせてください。"
  apply TextII.oneNotPositiveEven
  Hint "等号の仮定で全体集合に書き換えます。"
  Hint (hidden := true) "入力例：`rw [h]`。変数名は画面に合わせてください。"
  rw [h]
  Hint "全体集合への所属は真です。"
  Hint (hidden := true) "入力例：`exact Set.mem_univ TextII.posOne`。変数名は画面に合わせてください。"
  exact Set.mem_univ TextII.posOne

NewTheorem TextII.oneNotPositiveEven

Conclusion "正の偶数は正の自然数全体の真部分集合です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 等しいと仮定します。 Lean：`intro h`\n2. 結論を導く定理の前提を新たな目標とする。 1が正の偶数でないという定理を使います。 Lean：`apply TextII.oneNotPositiveEven`\n3. 等式または同値を用いて書き換える。 等号の仮定で全体集合に書き換えます。 Lean：`rw [h]`\n4. 得られた証明を現在の結論に適用する。 全体集合への所属は真です。 Lean：`exact Set.mem_univ TextII.posOne`"
