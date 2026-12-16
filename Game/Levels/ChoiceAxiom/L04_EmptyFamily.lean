import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 4
Title "空の添字集合なら選択関数は存在する"

Introduction "
空集合が族の中にある場合と、族自体が空の場合は異なります。後者では選択する添字が一つもありません。
"

/-- 空の添字集合なら選択関数は存在する。 -/
Statement {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  Hint (strict := true) "空の型からの写像を証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨fun i => Empty.elim i, ?_⟩`"
  refine ⟨fun i => Empty.elim i, ?_⟩
  Hint (strict := true) "任意の添字について選択条件を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`intro i`"
  intro i
  Hint (strict := true) "添字そのものが存在しないので任意の結論が従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact Empty.elim {i}`"
  exact Empty.elim i

NewTheorem TextII.noChoiceWithEmpty

Conclusion "
### 証明を振り返る
添字が空なら、値を指定すべき場所が一つもありません。空の定義域からの関数は存在し、全添字での所属条件も自動的に成り立ちます。
"
