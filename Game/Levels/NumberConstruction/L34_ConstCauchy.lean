import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 34
Title "定数列は Cauchy 列"

Introduction "
定数列では、離れた二つの番号を選んでも項の差はどうなるでしょうか。

これからは Lean の有理数 `ℚ` を使います。`TextII.RatCauchy` は、どんな正の誤差 ε に対しても、ある番号 N 以降の任意の二項の距離が ε 未満になるという条件です。

`TextII.constSeq a` は数列とこの条件の証明を組にした `TextII.CauchySeq` の元です。画面の `↑(TextII.constSeq a)` は、その数列だけを取り出したものです。ここでは条件を定義から確かめ直しましょう。
"

/-- 定数列は Cauchy 列。 -/
Statement (a : ℚ) : TextII.RatCauchy (TextII.constSeq a) := by
  Hint "任意の誤差と、それが正であるという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint "何項目まで待つ必要がありますか。すべての項が同じことを使って開始番号を指定します。"
  Hint (hidden := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint "指定した番号以降の二つの添字と、それぞれの下限の条件を受け取ります。"
  Hint (hidden := true) "入力例　`intro m n hm hn`"
  intro m n hm hn
  Hint "`TextII.constSeq` の値を開き、同じ値の差と 0 の絶対値を簡約します。"
  Hint (hidden := true) "入力例　`simp only [TextII.constSeq, sub_self, abs_zero]`"
  simp only [TextII.constSeq, sub_self, abs_zero]
  Hint "残った不等式は、最初に受け取った誤差の条件です。"
  Hint (hidden := true) "入力例　`exact {hε}`"
  exact hε

NewDefinition TextII.RatCauchy TextII.CauchySeq TextII.constSeq
NewTheorem TextII.ratMulHalf abs_zero sub_self

Conclusion "
### 証明を振り返る
どの二項の距離も 0 で、正の ε より小さくなります。開始番号は ε によらず 0 で十分なので、定数列は Cauchy 列です。
"
