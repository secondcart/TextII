import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 25
Title "異なる先頭なら三進級数の値も異なる"

Introduction "異なる先頭なら三進級数の値も異なる。\n\nこの問題の最初の方針：仮定を置くか、任意の対象を固定する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 異なる先頭なら三進級数の値も異なる。 -/
Statement (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  Hint "二つの級数の値が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "a の値は1/3以下です。"
  Hint (hidden := true) "入力例：`have h₁ := TextII.headZeroUpper a ha`。変数名は画面に合わせてください。"
  have h₁ := TextII.headZeroUpper a ha
  Hint (strict := true) "b の値は2/3以上です。"
  Hint (hidden := true) "入力例：`have h₂ := TextII.headOneLower b hb`。変数名は画面に合わせてください。"
  have h₂ := TextII.headOneLower b hb
  Hint "二つの範囲は交わらないので矛盾します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.headZeroUpper TextII.headOneLower

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの級数の値が等しいと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 a の値は1/3以下です。 Lean：`have h₁ := TextII.headZeroUpper a ha`\n3. 後で利用する中間結果を証明する。 b の値は2/3以上です。 Lean：`have h₂ := TextII.headOneLower b hb`\n4. 線形の等式・不等式から結論を導く。 二つの範囲は交わらないので矛盾します。 Lean：`linarith`"
