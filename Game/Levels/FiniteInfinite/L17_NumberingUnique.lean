import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 17
Title "二つの番号付けの個数は等しい"

Introduction "u : Fin m ≃ α と v : Fin n ≃ α を合成し、Fin m ≃ Fin n を作ります。"

/-- 二つの番号付けの個数は等しい。 -/
Statement {α : Type*} (m n : ℕ) (u : Fin m ≃ α) (v : Fin n ≃ α) : m = n := by
  Hint "u と v の逆写像の合成に、命題17.2を適用します。"
  exact TextII.finEquivSize m n (u.trans v.symm)

NewTheorem TextII.finEquivSize

Conclusion "数える方法によって要素数は変わりません。"
