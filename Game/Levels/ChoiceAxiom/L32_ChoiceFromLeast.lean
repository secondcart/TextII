import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 32
Title "演習24.3(4)-C：最小元の存在条件から選択関数の存在"

Introduction "演習24.3(4)-C：最小元の存在条件から選択関数の存在。仮定と証明目標を確認しましょう。"

/-- 演習24.3(4)-C：最小元の存在条件から選択関数の存在。 -/
Statement {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  Hint "各集合の最小元を選ぶ写像を証人とします。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.leastChoice r hw A hA, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.leastChoice r hw A hA, ?_⟩
  Hint "その写像の選択条件を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.leastChoiceValid r hw A hA`。変数名は画面に合わせてください。"
  exact TextII.leastChoiceValid r hw A hA

NewTheorem TextII.choiceLeastUnique

Conclusion "ZF では整列順序による一意な最小元のグラフを分出で作れます。ここでの Lean コードはその構成を表現しますが、Classical.choose に依存します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 各集合の最小元を選ぶ写像を証人とします。 Lean：`refine ⟨TextII.leastChoice r hw A hA, ?_⟩`\n2. 得られた証明を現在の結論に適用する。 その写像の選択条件を適用します。 Lean：`exact TextII.leastChoiceValid r hw A hA`"
