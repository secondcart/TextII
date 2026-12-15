import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 6
Title "一般の選択関数の存在"

Introduction "一般の選択関数の存在。仮定と証明目標を確認しましょう。"

/-- 一般の選択関数の存在。 -/
Statement {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  Hint "一般の選択による写像を証人とします。"
  refine ⟨TextII.chooseFrom A h, ?_⟩
  Hint "前問の証明で選択条件を満たします。"
  exact TextII.chooseFromValid A h

NewTheorem TextII.chooseFromValid

Conclusion "一般の選択関数の存在を証明できました。"
