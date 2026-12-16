import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 9
Title "有限選択：帰納法の基底段階"

Introduction "有限選択：帰納法の基底段階。仮定と証明目標を確認しましょう。"

/-- 有限選択：帰納法の基底段階。 -/
Statement {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  Hint "0 個の集合族と非空性の仮定を取ります。"
  Hint (hidden := true) "入力例：`intro A hA`。変数名は画面に合わせてください。"
  intro A hA
  Hint "空の添字型からの写像を証人とします。"
  Hint (hidden := true) "入力例：`refine ⟨Fin.elim0, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨Fin.elim0, ?_⟩
  Hint "選択条件を示すため添字を取ります。"
  Hint (hidden := true) "入力例：`intro i`。変数名は画面に合わせてください。"
  intro i
  Hint "Fin 0 には元が存在しません。"
  Hint (hidden := true) "入力例：`exact Fin.elim0 i`。変数名は画面に合わせてください。"
  exact Fin.elim0 i


Conclusion "有限選択：帰納法の基底段階を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 0 個の集合族と非空性の仮定を取ります。 Lean：`intro A hA`\n2. 現在のゴールに対応する証明操作を行う。 空の添字型からの写像を証人とします。 Lean：`refine ⟨Fin.elim0, ?_⟩`\n3. 仮定を置くか、任意の対象を固定する。 選択条件を示すため添字を取ります。 Lean：`intro i`\n4. 得られた証明を現在の結論に適用する。 Fin 0 には元が存在しません。 Lean：`exact Fin.elim0 i`"
