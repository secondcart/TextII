import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 43
Title "対角線論法を集合の言葉で表す"

Introduction "
二値列で true になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

式を整理して `(!f n n) = true ↔ ¬f n n = true` という形で考えてみましょう。
"

/-- 対角線論法を集合の言葉で表す。 -/
Statement (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  Hint (strict := true) "集合の外延性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の添字を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro n`"
  intro n
  Hint (strict := true) "対角成分の反転と集合への非所属を比較する形に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`change (!({f} {n} {n})) = true ↔ ¬ {f} {n} {n} = true`"
  change (!(f n n)) = true ↔ ¬ f n n = true
  Hint (strict := true) "false と true の二つの場合を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {f} {n} {n} <;> decide`"
  cases f n n <;> decide

NewTheorem TextII.diagonalSet

Conclusion "
### 証明を振り返る
第 n 列の第 n 成分を反転する操作は、第 n 集合に n が入らないときだけ n を選ぶ操作に対応します。これが集合で書いた対角線です。
"
