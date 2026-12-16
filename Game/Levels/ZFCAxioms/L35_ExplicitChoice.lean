import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 35
Title "明示的な規則による選択"

Introduction "
各添字に対して候補があることと、すべての添字に一斉に値を割り当てる一つの関数があることを、量化の順番で区別します。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。
"

/-- 明示的な規則による選択。 -/
Statement : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  Hint (strict := true) "具体的に各 n を選ぶ関数を与えます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨fun n => n, ?_⟩`"
  refine ⟨fun n => n, ?_⟩
  Hint (strict := true) "任意の添字について確認します。"
  Hint (hidden := true) (strict := true) "入力例　`intro n`"
  intro n
  Hint (strict := true) "選んだ値は第一の候補 {n} に等しいです。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl rfl`"
  exact Or.inl rfl

NewTheorem TextII.chooseAll TextII.explicitChoice

Conclusion "
### 証明を振り返る
n と n + 1 のどちらかを選ぶには、すべての n で n 自身を返せば十分です。この場合は選択関数を式で直接指定できます。
"
