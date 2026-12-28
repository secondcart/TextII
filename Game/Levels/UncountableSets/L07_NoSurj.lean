import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 7
Title "どの列挙も全射ではない"

Introduction "
表の行をどんな順に並べても、第6問でどの行とも異なると示した列に行番号を付けられるでしょうか。

全射ならば、どの二値列にもそれと等しい行があるはずです。表そのものから作った列にもこの条件を使ってみましょう。
"

/-- どの列挙も全射ではない。 -/
Statement (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  Hint "どの列にも行番号があると仮定します。"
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
  Hint "第6問の不等号に合わせ、行と反転した列の等号の向きを逆にします。"
  Hint (hidden := true) "入力例　`exact TextII.diagonalNe {f} {n} {hn}.symm`"
  exact TextII.diagonalNe f n hn.symm

NewTheorem TextII.diagonalNe

Conclusion "
### 証明を振り返る
全射だと仮定して、対角線を反転した列が第 n 行に現れるとします。第6問よりその行とは異なるので矛盾します。どの表からも具体的に一列を作れるため、ここまでの議論に排中律も選択公理も要りません。
"
