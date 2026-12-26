import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 43
Title "対角線論法を集合の言葉で表す"

Introduction "
第5問の表の各行を、今度は自然数の部分集合と読みましょう。第 n 行の第 n 成分を反転する操作は、どんな所属条件に変わりますか。

行番号 n 自身が、その行の集合に入っているかどうかに注目します。
"

/-- 対角線論法を集合の言葉で表す。 -/
Statement (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  Hint "集合の外延性を使って、行番号を一つ固定しましょう。"
  Hint (hidden := true) "入力例　`ext n`"
  ext n
  Hint "対角成分の反転と集合への非所属を比較する形に展開します。"
  Hint (hidden := true) "入力例　`change (!({f} {n} {n})) = true ↔ ¬ {f} {n} {n} = true`"
  change (!(f n n)) = true ↔ ¬ f n n = true
  Hint "`false` と `true` の二つの場合を調べます。"
  Hint (hidden := true) "入力例　`cases {f} {n} {n} <;> decide`"
  cases f n n <;> decide


Conclusion "
### 証明を振り返る
対角線を反転した列の集合には、第 n 行の集合に n が入っていないとき、かつそのときに限って n が入ります。この集合はどの行の集合とも、その行番号の所属で食い違います。
"
