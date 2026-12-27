import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 42
Title "定数列 1 と近似列は同値"

Introduction "
第41問で一列の二項を比べました。今度は定数列 1 と `TextII.nearOneSeq` の同じ番号の項を比べます。第40問にはどの誤差を渡せばよいでしょうか。
"

/-- 定数列 1 と近似列は同値。 -/
Statement : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  Hint "二列の距離に対する正の誤差を受け取ります。"
  Hint (hidden := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint (strict := true) "差に現れる逆数は一つです。第40問で、その絶対値が指定された誤差未満となる番号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.recipSmall {ε} {hε} with ⟨N, hN⟩`"
  rcases TextII.recipSmall ε hε with ⟨N, hN⟩
  Hint "その評価を始められる番号を指定します。"
  Hint (hidden := true) "入力例　`refine ⟨{N}, ?_⟩`"
  refine ⟨N, ?_⟩
  Hint "選んだ番号以降の任意の項を比べます。"
  Hint (hidden := true) "入力例　`intro n hn`"
  intro n hn
  Hint "第35問で作った定数列の組を開き、数列の部分を取り出せるようにしましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.constSeq`"
  unfold TextII.constSeq
  Hint "定数列と近似列の各項を、1 と逆数を使う式に読み替えます。"
  Hint (hidden := true) "入力例　`change |1 - (1 + TextII.recip {n})| < {ε}`"
  change |1 - (1 + TextII.recip n)| < ε
  Hint (strict := true) "1 から近似値を引いた式を、逆数一項だけの式に整理します。"
  Hint (hidden := true) (strict := true) "入力例　`have he : 1 - (1 + TextII.recip {n}) = -TextII.recip {n} := by ring`"
  have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring
  Hint "差の式を書き換え、絶対値の中の負号を外します。"
  Hint (hidden := true) "入力例　`rw [{he}, abs_neg]`"
  rw [he, abs_neg]
  Hint "第40問から得た評価をこの添字に適用します。"
  Hint (hidden := true) "入力例　`exact {hN} {n} {hn}`"
  exact hN n hn

NewDefinition TextII.nearOneSeq
NewTheorem TextII.nearOneCauchy

Conclusion "
### 証明を振り返る
二列の差の絶対値は 1/(n + 1) です。第40問によってどんな正の ε よりも小さくできるので、二列は同値です。
"
