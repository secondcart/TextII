import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 11
Title "有限選択：帰納段階"

Introduction "
有限個の集合から一つずつ選びます。先頭の集合で選んだ元と、残りに帰納法の仮定を適用して得た関数を組み合わせます。

n+1 個の非空集合の族を取ります。
"

/-- 有限選択：帰納段階。 -/
Statement {α : Type*} (n : ℕ) (ih : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) : ∀ A : Fin (n + 1) → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin (n + 1) → α, TextII.IsChoiceFunction A c := by
  Hint (strict := true) "{n}+1 個の非空集合の族を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro A hA`"
  intro A hA
  Hint (strict := true) "最初の集合の非空性から一つの元を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hA} 0 with ⟨x, hx⟩`"
  rcases hA 0 with ⟨x, hx⟩
  Hint (strict := true) "残りの {n} 個に帰納法の仮定を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {ih} (fun i => {A} i.succ) (fun i => {hA} i.succ) with ⟨c, hc⟩`"
  rcases ih (fun i => A i.succ) (fun i => hA i.succ) with ⟨c, hc⟩
  Hint (strict := true) "先頭と残りの選択を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨Fin.cases {x} {c}, ?_⟩`"
  refine ⟨Fin.cases x c, ?_⟩
  Hint (strict := true) "前問で証明した選択条件を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.choiceConsValid {n} {A} {x} {c} {hx} {hc}`"
  exact TextII.choiceConsValid n A x c hx hc

NewTheorem TextII.choiceConsValid

Conclusion "
### 証明を振り返る
n + 1 個から一つを分け、残る n 個には帰納仮定を使います。先頭の選択と合わせれば n + 1 個すべての選択が完成します。
"
