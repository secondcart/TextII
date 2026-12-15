import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 10
Title "有限選択：先頭と残りを組み合わせる"

Introduction "Fin.cases x c は0で x、j.succ で c j を返す写像です。添字に依存する証明目標も Fin.cases で場合分けできます。"

/-- 有限選択：先頭と残りを組み合わせる。 -/
Statement {α : Type*} (n : ℕ) (A : Fin (n + 1) → Set α) (x : α) (c : Fin n → α) (hx : x ∈ A 0) (hc : TextII.IsChoiceFunction (fun i => A i.succ) c) : TextII.IsChoiceFunction A (Fin.cases x c) := by
  Hint "任意の添字について考えます。"
  intro i
  Hint "添字が0の場合と後続の場合に分けます。"
  refine Fin.cases (motive := fun k => Fin.cases x c k ∈ A k) ?_ ?_ i
  Hint "先頭では x を返すという計算規則を使います。"
  rw [Fin.cases_zero]
  Hint "x は最初の集合の元です。"
  exact hx
  Hint "後続の添字を取ります。"
  intro j
  Hint "後続では残りの写像 c の値を返します。"
  rw [Fin.cases_succ]
  Hint "残りの集合族について選択条件が成立します。"
  exact hc j

NewTheorem TextII.finiteChoiceZero

Conclusion "有限選択：先頭と残りを組み合わせるを証明できました。"
