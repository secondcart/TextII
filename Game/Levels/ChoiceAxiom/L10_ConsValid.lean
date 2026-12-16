import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 10
Title "有限選択：先頭と残りを組み合わせる"

Introduction "Fin.cases x c は0で x、j.succ で c j を返す写像です。添字に依存する証明目標も Fin.cases で場合分けできます。"

/-- 有限選択：先頭と残りを組み合わせる。 -/
Statement {α : Type*} (n : ℕ) (A : Fin (n + 1) → Set α) (x : α) (c : Fin n → α) (hx : x ∈ A 0) (hc : TextII.IsChoiceFunction (fun i => A i.succ) c) : TextII.IsChoiceFunction A (Fin.cases x c) := by
  Hint "任意の添字について考えます。"
  Hint (hidden := true) "入力例：`intro i`。変数名は画面に合わせてください。"
  intro i
  Hint "添字が0の場合と後続の場合に分けます。"
  Hint (hidden := true) "入力例：`refine Fin.cases (motive := fun k => Fin.cases x c k ∈ A k) ?_ ?_ i`。変数名は画面に合わせてください。"
  refine Fin.cases (motive := fun k => Fin.cases x c k ∈ A k) ?_ ?_ i
  Hint "先頭では x を返すという計算規則を使います。"
  Hint (hidden := true) "入力例：`rw [Fin.cases_zero]`。変数名は画面に合わせてください。"
  rw [Fin.cases_zero]
  Hint "x は最初の集合の元です。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx
  Hint "後続の添字を取ります。"
  Hint (hidden := true) "入力例：`intro j`。変数名は画面に合わせてください。"
  intro j
  Hint "後続では残りの写像 c の値を返します。"
  Hint (hidden := true) "入力例：`rw [Fin.cases_succ]`。変数名は画面に合わせてください。"
  rw [Fin.cases_succ]
  Hint "残りの集合族について選択条件が成立します。"
  Hint (hidden := true) "入力例：`exact hc j`。変数名は画面に合わせてください。"
  exact hc j

NewTheorem TextII.finiteChoiceZero

Conclusion "有限選択：先頭と残りを組み合わせるを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の添字について考えます。 Lean：`intro i`\n2. 現在のゴールに対応する証明操作を行う。 添字が0の場合と後続の場合に分けます。 Lean：`refine Fin.cases (motive := fun k => Fin.cases x c k ∈ A k) ?_ ?_ i`\n3. 等式または同値を用いて書き換える。 先頭では x を返すという計算規則を使います。 Lean：`rw [Fin.cases_zero]`\n4. 得られた証明を現在の結論に適用する。 x は最初の集合の元です。 Lean：`exact hx`\n5. 仮定を置くか、任意の対象を固定する。 後続の添字を取ります。 Lean：`intro j`\n6. 等式または同値を用いて書き換える。 後続では残りの写像 c の値を返します。 Lean：`rw [Fin.cases_succ]`\n7. 得られた証明を現在の結論に適用する。 残りの集合族について選択条件が成立します。 Lean：`exact hc j`"
