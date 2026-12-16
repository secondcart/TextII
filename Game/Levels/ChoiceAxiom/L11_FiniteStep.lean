import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 11
Title "有限選択：帰納段階"

Introduction "有限選択：帰納段階。仮定と証明目標を確認しましょう。"

/-- 有限選択：帰納段階。 -/
Statement {α : Type*} (n : ℕ) (ih : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) : ∀ A : Fin (n + 1) → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin (n + 1) → α, TextII.IsChoiceFunction A c := by
  Hint "n+1 個の非空集合の族を取ります。"
  Hint (hidden := true) "入力例：`intro A hA`。変数名は画面に合わせてください。"
  intro A hA
  Hint "最初の集合の非空性から一つの元を取り出します。"
  Hint (hidden := true) "入力例：`rcases hA 0 with ⟨x, hx⟩`。変数名は画面に合わせてください。"
  rcases hA 0 with ⟨x, hx⟩
  Hint "残りの n 個に帰納法の仮定を適用します。"
  Hint (hidden := true) "入力例：`rcases ih (fun i => A i.succ) (fun i => hA i.succ) with ⟨c, hc⟩`。変数名は画面に合わせてください。"
  rcases ih (fun i => A i.succ) (fun i => hA i.succ) with ⟨c, hc⟩
  Hint "先頭と残りの選択を組み合わせます。"
  Hint (hidden := true) "入力例：`refine ⟨Fin.cases x c, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨Fin.cases x c, ?_⟩
  Hint "前問で証明した選択条件を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.choiceConsValid n A x c hx hc`。変数名は画面に合わせてください。"
  exact TextII.choiceConsValid n A x c hx hc

NewTheorem TextII.choiceConsValid

Conclusion "有限選択：帰納段階を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 n+1 個の非空集合の族を取ります。 Lean：`intro A hA`\n2. 仮定を分解し、必要な証人や条件を取り出す。 最初の集合の非空性から一つの元を取り出します。 Lean：`rcases hA 0 with ⟨x, hx⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 残りの n 個に帰納法の仮定を適用します。 Lean：`rcases ih (fun i => A i.succ) (fun i => hA i.succ) with ⟨c, hc⟩`\n4. 現在のゴールに対応する証明操作を行う。 先頭と残りの選択を組み合わせます。 Lean：`refine ⟨Fin.cases x c, ?_⟩`\n5. 得られた証明を現在の結論に適用する。 前問で証明した選択条件を適用します。 Lean：`exact TextII.choiceConsValid n A x c hx hc`"
