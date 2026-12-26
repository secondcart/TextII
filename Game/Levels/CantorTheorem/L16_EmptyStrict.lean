import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 16
Title "空の型にも Cantor の定理が成り立つ"

Introduction "
第14・15問を合わせると、`Empty` と `Set Empty` の要素数はそれぞれいくつですか。

今度は第13問の定理を使い、仮定に型の非空性が含まれていなかったことを確かめましょう。
"

/-- 空の型にも Cantor の定理が成り立つ。 -/
Statement : TextII.SizeLT Empty (Set Empty) := by
  Hint "第13問の定理で、比較の出発点になる型を `Empty` にします。"
  Hint (hidden := true) "入力例　`exact TextII.cantorStrict Empty`"
  exact TextII.cantorStrict Empty

NewTheorem TextII.cantorStrict TextII.cantorEmptyPowerUnique

Conclusion "
### 紙の証明
`Empty` から `Set Empty` へは入力のない写像があり、これは単射です。ところが `∅ : Set Empty` に写る入力は一つもないので、全射はありません。濃度の比較は、この場合は 0 と 1 の比較です。
"
