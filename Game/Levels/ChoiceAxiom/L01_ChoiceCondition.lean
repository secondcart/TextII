import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 1
Title "選択関数の条件"

Introduction "
集合族 A は添字 i に集合 A i を対応させます。選択関数は各集合に属する元を一つ返します。
"

/-- 選択関数の条件。 -/
Statement {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ A i := by
  Hint (strict := true) "選択関数の条件を添字 {i} に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hc} {i}`"
  exact hc i

NewDefinition TextII.IsChoiceFunction

Conclusion "
### 証明を振り返る
選択関数 c は、どの添字 i に対しても、その場所の集合 A i の元を一つ返す関数です。選んだ値どうしが異なる必要はありません。
"
