import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 1
Title "選択関数の条件"

Introduction "
添字 `i` ごとに候補の集合 `A i` があります。関数 `c` がどの添字でも候補の中から一つ選んでいることを、どんな式で書けますか。

`A : ι → Set α` に対して、`c : ι → α` が `∀ i, c i ∈ A i` を満たすとき、`c` をこの族の選択関数と呼びます。
"

/-- 選択関数の条件。 -/
Statement {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ A i := by
  Hint "すべての添字についての仮定 `{hc}` に、調べたい添字を渡しましょう。"
  Hint (hidden := true) "入力例　`exact {hc} {i}`"
  exact hc i

NewDefinition TextII.IsChoiceFunction
NewTheorem TextII.choiceMem
DisabledTheorem TextII.choiceMem

Conclusion "
### 証明を振り返る
`TextII.IsChoiceFunction A c` は各添字での所属を一つにまとめた命題です。`hc i` とすると、指定した集合での条件だけを取り出せます。異なる添字で同じ値を選んでも構いません。
"
