import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 7
Title "選んだ元は集合族の和集合に属する"

Introduction "選んだ元は集合族の和集合に属する。仮定と証明目標を確認しましょう。"

/-- 選んだ元は集合族の和集合に属する。 -/
Statement {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  Hint "和集合への所属を添字の存在に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.mem_iUnion.mpr`。変数名は画面に合わせてください。"
  apply Set.mem_iUnion.mpr
  Hint "元を選んだ添字 i を証人にします。"
  Hint (hidden := true) "入力例：`exact ⟨i, hc i⟩`。変数名は画面に合わせてください。"
  exact ⟨i, hc i⟩

NewTheorem TextII.choiceExists

Conclusion "選んだ元は集合族の和集合に属するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 和集合への所属を添字の存在に帰着します。 Lean：`apply Set.mem_iUnion.mpr`\n2. 得られた証明を現在の結論に適用する。 元を選んだ添字 i を証人にします。 Lean：`exact ⟨i, hc i⟩`"
