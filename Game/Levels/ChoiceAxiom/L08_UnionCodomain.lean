import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 8
Title "終域を和集合に変更する"

Introduction "
集合族 A に対する選択関数 c の条件は、すべての添字 i で c(i) ∈ A(i) となることです。空の集合が含まれる場合と、添字が一つもない場合を比べます。

ここで示すのは `↑(TextII.intoChoiceUnion A c hc i) ∈ A i` です。
"

/-- 終域を和集合に変更する。 -/
Statement {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : (TextII.intoChoiceUnion A c hc i).val ∈ A i := by
  Hint (strict := true) "選択関数の条件がそのまま使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hc} {i}`"
  exact hc i

NewDefinition TextII.intoChoiceUnion
NewTheorem TextII.choiceInUnion

Conclusion "
### 証明を振り返る
どの選択値も和集合に属することが分かれば、値にその所属証明を添えて終域を和集合に限定できます。
"
