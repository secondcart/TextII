import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 31
Title "正の自然数の最小元は1"

Introduction "正の自然数の最小元は1。定義と既習の定理を一つずつ使いましょう。"

/-- 正の自然数の最小元は1。 -/
Statement (n : TextII.PosNat) : TextII.posOne ≤ n := by
  Hint (strict := true) "部分型に含まれる正値性を取り出します。"
  Hint (hidden := true) "入力例：`have hn := n.property`。変数名は画面に合わせてください。"
  have hn := n.property
  Hint "正の自然数の順序を通常の自然数の順序に直します。"
  Hint (hidden := true) "入力例：`change 1 ≤ n.val`。変数名は画面に合わせてください。"
  change 1 ≤ n.val
  Hint "0より大きい自然数は1以上です。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.noMultiplicativeBijection

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 部分型に含まれる正値性を取り出します。 Lean：`have hn := n.property`\n2. 定義上等しい具体的な式に読み替える。 正の自然数の順序を通常の自然数の順序に直します。 Lean：`change 1 ≤ n.val`\n3. 整数・自然数の線形算術を確認する。 0より大きい自然数は1以上です。 Lean：`omega`"
