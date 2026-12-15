import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 4
Title "空の添字集合なら選択関数は存在する"

Introduction "空集合が族の中にある場合と、族自体が空の場合は異なります。後者では選択する添字が一つもありません。"

/-- 空の添字集合なら選択関数は存在する。 -/
Statement {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  Hint "空の型からの写像を証人に選びます。"
  refine ⟨fun i => Empty.elim i, ?_⟩
  Hint "任意の添字について選択条件を証明します。"
  intro i
  Hint "添字そのものが存在しないので任意の結論が従います。"
  exact Empty.elim i

NewTheorem TextII.noChoiceWithEmpty

Conclusion "空の添字集合なら選択関数は存在するを証明できました。"
