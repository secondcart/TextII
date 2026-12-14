import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 16
Title "命題17.2：要素数の一意性"

Introduction "P(m) を「任意の n について Fin m と Fin n が全単射なら m = n」とします。Nat.rec は基底段階と帰納段階から P(m) を証明する自然数の帰納原理です。ゲームでは一行入力のため既に証明した段階を組み合わせます。"

/-- 命題17.2：要素数の一意性。 -/
Statement (m : ℕ) : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  Hint "帰納原理 Nat.rec に命題、基底、帰納段階、m を渡します。"
  exact Nat.rec (motive := fun k => ∀ n : ℕ, (Fin k ≃ Fin n) → k = n) TextII.finSizeZero TextII.finSizeStep m

NewTheorem TextII.finSizeStep

Conclusion "要素数の一意性を数学的帰納法で証明しました。card_congr は使っていません。"
