import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 14
Title "命題17.2：両方が後続の場合"

Introduction "帰納法の仮定 ih は任意の n に対する命題です。小さい全単射を作り、ih を適用します。"

/-- 命題17.2：両方が後続の場合。 -/
Statement (m n : ℕ) (ih : ∀ k : ℕ, (Fin m ≃ Fin k) → m = k) (e : Fin (m + 1) ≃ Fin (n + 1)) : m + 1 = n + 1 := by
  Hint "対応する一組の元を除いた全単射を作ります。"
  have h : m = n := ih n (TextII.smallerFinEquiv m n e)
  Hint "等号の両辺に Nat.succ を適用します。"
  exact congrArg Nat.succ h

NewTheorem TextII.finSizeZero

Conclusion "n を一般化しているため、帰納法の仮定に一つ小さい番号を渡せます。"
