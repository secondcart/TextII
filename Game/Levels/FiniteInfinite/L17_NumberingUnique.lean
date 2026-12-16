import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 17
Title "二つの番号付けの個数は等しい"

Introduction "
u : Fin m ≃ α と v : Fin n ≃ α を合成し、Fin m ≃ Fin n を作ります。
"

/-- 二つの番号付けの個数は等しい。 -/
Statement {α : Type*} (m n : ℕ) (u : Fin m ≃ α) (v : Fin n ≃ α) : m = n := by
  Hint (strict := true) "{u} と {v} の逆写像の合成に、要素数の一意性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.finEquivSize {m} {n} ({u}.trans {v}.symm)`"
  exact TextII.finEquivSize m n (u.trans v.symm)

NewTheorem TextII.finEquivSize

Conclusion "
### 証明を振り返る
同じ型への二つの番号付けの一方を逆にたどると、二つの番号の型の間に全単射ができます。したがって番号の個数は一致します。
"
