import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 13
Title "命題17.2：帰納法の基底段階"

Introduction "Fin 0 と Fin n の全単射があれば n = 0 です。n=0 と後続の場合に分けます。"

/-- 命題17.2：帰納法の基底段階。 -/
Statement : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  Hint "n と全単射 e を導入します。"
  intro n e
  Hint "n が0か後続かに場合分けします。"
  cases n
  Hint "n=0 の場合は反射律です。"
  rfl
  Hint "後続の Fin は0を持ちます。逆写像で Fin 0 の元を作ると矛盾します。"
  exact Fin.elim0 (e.symm 0)


Conclusion "空の集合と全単射になる番号の集合も空です。"
