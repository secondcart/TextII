import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 11
Title "非空の集合が一つ増えたとき"

Introduction "
第10問の二つの材料を、各集合の非空性と `n` 個の場合の帰納法の仮定からどう用意しますか。
"

/-- 非空の集合が一つ増えたとき。 -/
Statement {α : Type*} (n : ℕ) (ih : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) : ∀ A : Fin (n + 1) → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin (n + 1) → α, TextII.IsChoiceFunction A c := by
  Hint "一つ増えた族と、どの集合にも元があるという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro A hA`"
  intro A hA
  Hint (strict := true) "先頭の非空性だけを分解して、値とその所属証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hA} 0 with ⟨x, hx⟩`"
  rcases hA 0 with ⟨x, hx⟩
  Hint (strict := true) "`{ih}` に残りの族を渡します。非空性の証明にも同じ添字のずらし方を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {ih} (fun i => {A} i.succ) (fun i => {hA} i.succ) with ⟨c, hc⟩`"
  rcases ih (fun i => A i.succ) (fun i => hA i.succ) with ⟨c, hc⟩
  Hint "第10問の関数で、今得た値と残りの選び方をつなぎましょう。"
  Hint (hidden := true) "入力例　`refine ⟨Fin.cases {x} {c}, ?_⟩`"
  refine ⟨Fin.cases x c, ?_⟩
  Hint "第10問の `TextII.choiceConsValid` に、先頭の所属と残りの選択条件を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.choiceConsValid {n} {A} {x} {c} {hx} {hc}`"
  exact TextII.choiceConsValid n A x c hx hc

NewTheorem TextII.finiteChoiceStep
DisabledTheorem TextII.finiteChoiceStep

Conclusion "
### 証明を振り返る
先頭の集合では存在の証明を一度分解します。残りは `fun i => A i.succ` という `n` 個の族です。帰納法の仮定が与えた関数と先頭の値をつなぎ、第10問で所属を確かめました。
"
