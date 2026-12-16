import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 7
Title "どの列挙も全射ではない"

Introduction "
列挙 f を表と見ます。第 n 行の第 n 成分が `f n n` です。この位置だけは必ず違うように、新しい列の第 n 成分を決めます。

対角線で作った列にも原像があるはずです。
"

/-- どの列挙も全射ではない。 -/
Statement (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  Hint "全射性を仮定します。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Branch
    have hpre := hf (TextII.diagonal f)
    Hint "{hpre} は反転した対角列にも番号があるという主張です。番号と、その番号の行が対角列に等しいという証明を取り出しましょう。"
    Hint (hidden := true) "入力例　`rcases {hpre} with ⟨n, hn⟩`"
    rcases hpre with ⟨n, hn⟩
  Hint (strict := true) "対角線で作った列にも原像があるはずです。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} (TextII.diagonal {f}) with ⟨n, hn⟩`"
  rcases hf (TextII.diagonal f) with ⟨n, hn⟩
  Hint "列全体の不一致に、向きを逆にした等号を適用します。"
  Hint (hidden := true) "入力例　`exact TextII.diagonalNe {f} {n} {hn}.symm`"
  exact TextII.diagonalNe f n hn.symm

NewTheorem TextII.diagonalNe

Conclusion "
### 証明を振り返る
列挙が全射なら、対角線を反転した列もどこかに現れます。その番号で両者の成分が必ず食い違うため、全射という仮定が崩れます。
"
