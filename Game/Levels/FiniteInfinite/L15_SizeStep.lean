import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 15
Title "命題17.2：帰納段階"

Introduction "Fin (m+1) は空ではありません。n が0なら矛盾し、後続なら前問の定理を適用します。"

/-- 命題17.2：帰納段階。 -/
Statement (m : ℕ) (ih : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n) : ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n := by
  Hint "n と全単射 e を導入します。"
  intro n e
  Hint "n が0か後続かに分けます。"
  cases n
  Hint "0 を e で送ると Fin 0 の元が得られるため矛盾します。"
  exact Fin.elim0 (e 0)
  Hint "後続の場合は前問の帰納段階を使います。二番目の引数は e から推論できます。"
  exact TextII.finSizeSuccSucc m _ ih e

NewTheorem TextII.finSizeSuccSucc

Conclusion "基底と帰納段階を組み合わせる準備ができました。"
