import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 43
Title "対角線論法を集合の言葉で表す"

Introduction "対角線論法を集合の言葉で表す。\n\nこの問題の最初の方針：結論を導く定理の前提を新たな目標とする。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 対角線論法を集合の言葉で表す。 -/
Statement (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の添字を取ります。"
  Hint (hidden := true) "入力例：`intro n`。変数名は画面に合わせてください。"
  intro n
  Hint "対角成分の反転と集合への非所属を比較する形に展開します。"
  Hint (hidden := true) "入力例：`change (!(f n n)) = true ↔ ¬ f n n = true`。変数名は画面に合わせてください。"
  change (!(f n n)) = true ↔ ¬ f n n = true
  Hint "false と true の二つの場合を調べます。"
  Hint (hidden := true) "入力例：`cases f n n <;> decide`。変数名は画面に合わせてください。"
  cases f n n <;> decide

NewTheorem TextII.diagonalSet

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を使います。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の添字を取ります。 Lean：`intro n`\n3. 定義上等しい具体的な式に読み替える。 対角成分の反転と集合への非所属を比較する形に展開します。 Lean：`change (!(f n n)) = true ↔ ¬ f n n = true`\n4. 現在のゴールに対応する証明操作を行う。 false と true の二つの場合を調べます。 Lean：`cases f n n <;> decide`"
