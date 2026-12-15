import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 11
Title "有限選択：帰納段階"

Introduction "有限選択：帰納段階。仮定と証明目標を確認しましょう。"

/-- 有限選択：帰納段階。 -/
Statement {α : Type*} (n : ℕ) (ih : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) : ∀ A : Fin (n + 1) → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin (n + 1) → α, TextII.IsChoiceFunction A c := by
  Hint "n+1 個の非空集合の族を取ります。"
  intro A hA
  Hint "最初の集合の非空性から一つの元を取り出します。"
  rcases hA 0 with ⟨x, hx⟩
  Hint "残りの n 個に帰納法の仮定を適用します。"
  rcases ih (fun i => A i.succ) (fun i => hA i.succ) with ⟨c, hc⟩
  Hint "先頭と残りの選択を組み合わせます。"
  refine ⟨Fin.cases x c, ?_⟩
  Hint "前問で証明した選択条件を適用します。"
  exact TextII.choiceConsValid n A x c hx hc

NewTheorem TextII.choiceConsValid

Conclusion "有限選択：帰納段階を証明できました。"
