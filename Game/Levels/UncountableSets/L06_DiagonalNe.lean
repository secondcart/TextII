import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 6
Title "対角線を反転した列はどの行とも異なる"

Introduction "
第5問で見つけた一か所の食い違いから、二本の列全体が違うと言えるでしょうか。

同じ関数なら、どの入力でも出力が一致します。第13回の `congrFun` で比べる位置を指定できます。
"

/-- 対角線を反転した列はどの行とも異なる。 -/
Statement (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  Hint "二つの列が等しいと仮定し、矛盾を導きます。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "列の等号 {h} から、同じ番号 {n} を両辺に渡したときの等号を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : TextII.diagonal {f} {n} = {f} {n} {n} := congrFun {h} {n}`"
  have hn : TextII.diagonal f n = f n n := congrFun h n
  Hint "{hn} は第5問で示した対角成分の不一致と矛盾します。"
  Hint (hidden := true) "入力例　`exact TextII.diagonalEntryNe {f} {n} {hn}`"
  exact TextII.diagonalEntryNe f n hn

NewTheorem TextII.diagonalEntryNe

Conclusion "
### 証明を振り返る
対角線を反転した列と第 n 行が同じなら、第 n 成分も同じです。これは第5問と矛盾します。行ごとに違いを見つける位置を変えてよいことが鍵です。
"
