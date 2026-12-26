import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 5
Title "対角成分の反転"

Introduction "
二値列を並べた表 `f : ℕ → TextII.BitSeq` を考えます。第 n 行の第 n 成分はどう書けるでしょうか。

`f n` は一本の列、`f n n` はその中の一成分です。対角線上の値を順に反転して作る新しい列を `TextII.diagonal f` と呼びます。
"

/-- 対角成分の反転。 -/
Statement (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  Hint "第 {n} 行の第 {n} 成分を反転した値が左辺に現れるように、定義を展開します。"
  Hint (hidden := true) "入力例　`change (!({f} {n} {n})) ≠ {f} {n} {n}`"
  change (!(f n n)) ≠ f n n
  Hint "反転前後の値は必ず異なります。"
  Hint (hidden := true) "入力例　`exact TextII.flipNe ({f} {n} {n})`"
  exact TextII.flipNe (f n n)

NewDefinition TextII.diagonal
NewTheorem TextII.flipNe

Conclusion "
### 紙の証明
新しい列の第 n 成分は `!(f n n)` です。第4問より、この値は第 n 行の同じ位置の値と必ず異なります。ここではまだ一成分だけを比較しています。
"
