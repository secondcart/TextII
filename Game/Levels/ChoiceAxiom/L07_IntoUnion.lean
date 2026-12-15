import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 7
Title "選んだ元は集合族の和集合に属する"

Introduction "選んだ元は集合族の和集合に属する。仮定と証明目標を確認しましょう。"

/-- 選んだ元は集合族の和集合に属する。 -/
Statement {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  Hint "和集合への所属を添字の存在に帰着します。"
  apply Set.mem_iUnion.mpr
  Hint "元を選んだ添字 i を証人にします。"
  exact ⟨i, hc i⟩

NewTheorem TextII.choiceExists

Conclusion "選んだ元は集合族の和集合に属するを証明できました。"
