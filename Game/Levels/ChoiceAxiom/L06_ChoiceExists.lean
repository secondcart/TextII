import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 6
Title "一般の選択関数の存在"

Introduction "一般の選択関数の存在。仮定と証明目標を確認しましょう。"

/-- 一般の選択関数の存在。 -/
Statement {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  Hint "一般の選択による写像を証人とします。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.chooseFrom A h, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.chooseFrom A h, ?_⟩
  Hint "前問の証明で選択条件を満たします。"
  Hint (hidden := true) "入力例：`exact TextII.chooseFromValid A h`。変数名は画面に合わせてください。"
  exact TextII.chooseFromValid A h

NewTheorem TextII.chooseFromValid

Conclusion "一般の選択関数の存在を証明できました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 一般の選択による写像を証人とします。 Lean：`refine ⟨TextII.chooseFrom A h, ?_⟩`\n2. 得られた証明を現在の結論に適用する。 前問の証明で選択条件を満たします。 Lean：`exact TextII.chooseFromValid A h`"
