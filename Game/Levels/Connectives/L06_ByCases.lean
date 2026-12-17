import Game.Topics.Connectives

World "Connectives"
Level 6
Title "排中律と by_cases の仕組み"

Introduction "
古典論理では、任意の命題 `P` について「`P` が成り立つか、`P` が成り立たないかのどちらかである」と考えます。これを排中律といい、`P ∨ ¬ P` と書きます。

今回は、`by_cases` が排中律をどう使うかを確かめます。ここでは `P` を判定する方法を仮定していないので、`by_cases hp : P` は古典論理の排中律を使って二つの場合を用意します。排中律をほかの論理規則だけから導く練習ではありません。

最初の場合には `hp : P` が、次の場合には `hp : ¬ P` が加わります。それぞれ選言のどちら側を示せるでしょうか。
"

/-- 排中律と by_cases の仕組み。 -/
Statement (P : Prop) : P ∨ ¬ P := by
  Hint (strict := true) "P が成り立つ場合と成り立たない場合に分けると、どちらにも結論の候補があります。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint "P が成り立つ場合なので、選言の左側を選びます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "この場合に得た P の証明をそのまま使えます。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "P が成り立たない場合は、右側の否定を選びましょう。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "場合分けで得た仮定自体が、P の否定になっています。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp

NewTactic by_cases
NewTheorem Classical.em

Conclusion "
### 証明を振り返る
`hp : P` を受け取った場合は左を、`hp : ¬ P` を受け取った場合は右を選べば、どちらでも `P ∨ ¬ P` が得られます。

二つの場合で尽くせる根拠は、最初の `by_cases` が使った排中律です。ここでは、すでに使える排中律を選言の形で書き表しました。同じ原理を直接使うなら `exact Classical.em P` の一手です。どちらの方法でも、具体的に `P` が真か偽かを計算したわけではありません。
"
