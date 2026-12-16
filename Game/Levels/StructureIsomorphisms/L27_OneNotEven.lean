import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 27
Title "1は偶数ではない"

Introduction "1は偶数ではない。定義と既習の定理を一つずつ使いましょう。"

/-- 1は偶数ではない。 -/
Statement : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  Hint "1が偶数と仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "2倍して1になる整数を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨n, hn⟩
  Hint "そのような整数は存在しません。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.doubleNotMul

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 1が偶数と仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 2倍して1になる整数を取り出します。 Lean：`rcases h with ⟨n, hn⟩`\n3. 整数・自然数の線形算術を確認する。 そのような整数は存在しません。 Lean：`omega`"
