import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 14
Title "命題17.2：両方が後続の場合"

Introduction "帰納法の仮定 ih は任意の n に対する命題です。小さい全単射を作り、ih を適用します。"

/-- 命題17.2：両方が後続の場合。 -/
Statement (m n : ℕ) (ih : ∀ k : ℕ, (Fin m ≃ Fin k) → m = k) (e : Fin (m + 1) ≃ Fin (n + 1)) : m + 1 = n + 1 := by
  Hint (strict := true) "対応する一組の元を除いた全単射を作ります。"
  Hint (hidden := true) "入力例：`have h : m = n := ih n (TextII.smallerFinEquiv m n e)`。変数名は画面に合わせてください。"
  have h : m = n := ih n (TextII.smallerFinEquiv m n e)
  Hint "等号の両辺に Nat.succ を適用します。"
  Hint (hidden := true) "入力例：`exact congrArg Nat.succ h`。変数名は画面に合わせてください。"
  exact congrArg Nat.succ h

NewTheorem TextII.finSizeZero

Conclusion "n を一般化しているため、帰納法の仮定に一つ小さい番号を渡せます。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 対応する一組の元を除いた全単射を作ります。 Lean：`have h : m = n := ih n (TextII.smallerFinEquiv m n e)`\n2. 得られた証明を現在の結論に適用する。 等号の両辺に Nat.succ を適用します。 Lean：`exact congrArg Nat.succ h`"
