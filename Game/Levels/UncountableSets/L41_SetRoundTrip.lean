import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 41
Title "集合を列に変換して復元する"

Introduction "集合を列に変換して復元する。\n\nこの問題の最初の方針：結論を導く定理の前提を新たな目標とする。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 集合を列に変換して復元する。 -/
Statement (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の自然数の所属を比較します。"
  Hint (hidden := true) "入力例：`intro n`。変数名は画面に合わせてください。"
  intro n
  Hint "所属を判定した真偽値が true であることと所属そのものは同値です。"
  Hint (hidden := true) "入力例：`simp [TextII.bitsToSet, TextII.setToBits]`。変数名は画面に合わせてください。"
  simp [TextII.bitsToSet, TextII.setToBits]

NewTheorem TextII.setRoundTrip

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を使います。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の自然数の所属を比較します。 Lean：`intro n`\n3. 指定された規則で式を簡約する。 所属を判定した真偽値が true であることと所属そのものは同値です。 Lean：`simp [TextII.bitsToSet, TextII.setToBits]`"
