import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 6
Title "すべての添字で同時に選ぶ"

Introduction "
第5問で確かめた所属を使って、族全体の選択関数の存在をどう示せますか。
"

/-- すべての添字で同時に選ぶ。 -/
Statement {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  Hint "すべての添字に対する値を返す、第5問の関数を存在の証人にします。"
  Hint (hidden := true) "入力例　`refine ⟨TextII.chooseFrom {A} {h}, ?_⟩`"
  refine ⟨TextII.chooseFrom A h, ?_⟩
  Hint "残った選択条件は、第5問の定理 `TextII.chooseFromValid` です。"
  Hint (hidden := true) "入力例　`exact TextII.chooseFromValid {A} {h}`"
  exact TextII.chooseFromValid A h

NewTheorem TextII.choiceExists
DisabledTheorem TextII.choiceExists

Conclusion "
### 証明を振り返る
各集合の非空性から `TextII.chooseFrom A h` という一つの関数を作り、第5問でその正しさを保証しました。任意の添字にわたる選び方を与えるため、関数の定義で `Classical.choose` を使っています。
"
