import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 6
Title "対角線で作った列は各列と異なる"

Introduction "
列挙 f を表と見ます。第 n 行の第 n 成分が `f n n` です。この位置だけは必ず違うように、新しい列の第 n 成分を決めます。

途中で `TextII.diagonal f n = f n n` が分かると、どの条件に使えるでしょうか。
"

/-- 対角線で作った列は各列と異なる。 -/
Statement (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  Hint (strict := true) "二つの列が等しいと仮定し、矛盾を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "列を第n成分に送る写像を等号の両辺に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : TextII.diagonal {f} {n} = {f} {n} {n} := congrArg (fun s : TextII.BitSeq => s {n}) {h}`"
  have hn : TextII.diagonal f n = f n n := congrArg (fun s : TextII.BitSeq => s n) h
  Hint (strict := true) "対角成分の不一致の成分の不一致と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.exercise20_3 {f} {n} {hn}`"
  exact TextII.exercise20_3 f n hn

NewTheorem TextII.exercise20_3

Conclusion "
### 証明を振り返る
作った列と第 n 列を比べると、第 n 成分だけは必ず異なります。列全体が違うことを示すには、この一か所の不一致で十分です。
"
