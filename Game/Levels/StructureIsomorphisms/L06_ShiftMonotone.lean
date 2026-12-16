import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 6
Title "同じ全単射は順序を保つ"

Introduction "同じ全単射は順序を保つ。定義と既習の定理を一つずつ使いましょう。"

/-- 同じ全単射は順序を保つ。 -/
Statement : Monotone TextII.shiftEquiv := by
  Hint "大小関係を仮定します。"
  Hint (hidden := true) "入力例：`intro x y hxy`。変数名は画面に合わせてください。"
  intro x y hxy
  Hint "1を足す写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change x + 1 ≤ y + 1`。変数名は画面に合わせてください。"
  change x + 1 ≤ y + 1
  Hint "両辺に同じ数を足しても順序は保たれます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.shiftNotAdd

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 大小関係を仮定します。 Lean：`intro x y hxy`\n2. 定義上等しい具体的な式に読み替える。 1を足す写像の定義を展開します。 Lean：`change x + 1 ≤ y + 1`\n3. 整数・自然数の線形算術を確認する。 両辺に同じ数を足しても順序は保たれます。 Lean：`omega`"
