import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 8
Title "終域を和集合に変更する"

Introduction "終域を和集合に変更する。仮定と証明目標を確認しましょう。"

/-- 終域を和集合に変更する。 -/
Statement {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : (TextII.intoChoiceUnion A c hc i).val ∈ A i := by
  Hint "部分型の値を取り出すと元の選択関数の値です。"
  change c i ∈ A i
  Hint "選択関数の条件がそのまま使えます。"
  exact hc i

NewDefinition TextII.intoChoiceUnion
NewTheorem TextII.choiceInUnion

Conclusion "終域を和集合に変更するを証明できました。"
