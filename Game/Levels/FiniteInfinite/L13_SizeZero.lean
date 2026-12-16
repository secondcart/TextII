import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 13
Title "帰納法の基底段階"

Introduction "
Fin 0 と Fin n の全単射があれば n = 0 です。n=0 と後続の場合に分けます。
"

/-- 帰納法の基底段階。 -/
Statement : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  Hint (strict := true) "n と全単射 e を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro n e`"
  intro n e
  Hint (strict := true) "{n} が0か後続かに場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`cases {n}`"
  cases n
  Hint (strict := true) "n=0 の場合は反射律です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl
  Hint (strict := true) "後続の Fin は0を持ちます。逆写像で Fin 0 の元を作ると矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Fin.elim0 ({e}.symm 0)`"
  exact Fin.elim0 (e.symm 0)

Conclusion "
### 紙の証明
全単射があり n が正なら、右側の番号 0 を逆写像で戻すと、空の型 Fin 0 に元ができてしまう。したがって n は 0 である。
"
