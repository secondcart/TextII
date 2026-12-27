import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 11
Title "出発点 I 自身も候補に含まれる"

Introduction "
帰納的集合 `I` から、余分な元を取り除きたいと考えます。`I` の中で帰納的な部分集合を集めた族には、少なくとも一つ候補があるでしょうか。

`TextII.inductiveSubsets z s I` の元は、`J ⊆ I` と帰納性をともに満たす集合 `J` です。
"

/-- 出発点 I 自身も候補に含まれる。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : I ∈ TextII.inductiveSubsets z s I := by
  Hint "候補の条件を、包含と帰納性に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "`{I} ⊆ {I}` を示すために元と所属を受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "所属先は変わっていません。今の仮定を渡します。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx
  Hint "残った帰納性はどの仮定ですか。"
  Hint (hidden := true) "入力例　`exact {hI}`"
  exact hI

NewDefinition TextII.inductiveSubsets
NewTheorem TextII.inductiveCandidate
DisabledTheorem TextII.inductiveCandidate

Conclusion "
### 証明を振り返る
`I ⊆ I` はいつでも成り立ち、`I` は仮定により帰納的です。したがって `I` 自身が候補です。部分集合にはもとの集合も含めます。
"
