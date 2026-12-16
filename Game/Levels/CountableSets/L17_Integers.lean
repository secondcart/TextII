import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 17
Title "整数は可算無限"

Introduction "
正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

ここで示すのは `TextII.CountablyInfinite ℤ` です。
"

/-- 整数は可算無限。 -/
Statement : TextII.CountablyInfinite ℤ := by
  Hint (strict := true) "定義が要求する自然数から整数への全単射を得るために逆写像を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.intEquiv.symm⟩`"
  exact ⟨TextII.intEquiv.symm⟩

NewDefinition TextII.intEquiv
NewTheorem TextII.intRankSurj

Conclusion "
### 紙の証明
0 以下の整数を偶数番、正の整数を奇数番に対応させた。番号から符号と絶対値を復元でき、どの番号も使われる。この全単射を逆にすれば、自然数から整数への全単射となる。
"
