import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 9
Title "有限選択：帰納法の基底段階"

Introduction "有限選択：帰納法の基底段階。仮定と証明目標を確認しましょう。"

/-- 有限選択：帰納法の基底段階。 -/
Statement {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  Hint "0 個の集合族と非空性の仮定を取ります。"
  intro A hA
  Hint "空の添字型からの写像を証人とします。"
  refine ⟨Fin.elim0, ?_⟩
  Hint "選択条件を示すため添字を取ります。"
  intro i
  Hint "Fin 0 には元が存在しません。"
  exact Fin.elim0 i


Conclusion "有限選択：帰納法の基底段階を証明できました。"
