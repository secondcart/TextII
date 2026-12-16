import Game.Doc.Support
import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 10
Title "有限選択：先頭と残りを組み合わせる"

Introduction "
Fin.cases x c は0で x、j.succ で c j を返す写像です。添字に依存する証明目標も Fin.cases で場合分けできます。
"

/-- 有限選択：先頭と残りを組み合わせる。 -/
Statement {α : Type*} (n : ℕ) (A : Fin (n + 1) → Set α) (x : α) (c : Fin n → α) (hx : x ∈ A 0) (hc : TextII.IsChoiceFunction (fun i => A i.succ) c) : TextII.IsChoiceFunction A (Fin.cases x c) := by
  Hint (strict := true) "任意の添字について考えます。"
  Hint (hidden := true) (strict := true) "入力例　`intro i`"
  intro i
  Hint (strict := true) "添字が0の場合と後続の場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`refine Fin.cases (motive := fun k => Fin.cases {x} {c} k ∈ {A} k) ?_ ?_ {i}`"
  refine Fin.cases (motive := fun k => Fin.cases x c k ∈ A k) ?_ ?_ i
  Hint (strict := true) "先頭では {x} を返すという計算規則を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Fin.cases_zero]`"
  rw [Fin.cases_zero]
  Hint (strict := true) "目標は `{x} ∈ {A} 0` です。{x} は最初の集合の元です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx
  Hint (strict := true) "後続の添字を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro j`"
  intro j
  Hint (strict := true) "後続では残りの写像 {c} の値を返します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Fin.cases_succ]`"
  rw [Fin.cases_succ]
  Hint (strict := true) "残りの集合族について選択条件が成立します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hc} {j}`"
  exact hc j

NewTheorem TextII.finiteChoiceZero Fin.cases_zero Fin.cases_succ

Conclusion "
### 証明を振り返る
添字 0 では先に選んだ x を返し、後続の添字では残りの族の選択関数を使います。この二つの場合で全添字を覆います。
"
