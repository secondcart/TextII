import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 11
Title "番号を一つ除いて詰め直す"

Introduction "
finSuccAboveEquiv p は Fin n から Fin (n+1) の p を除いた部分型への全単射です。番号を詰める写像はその逆向きです。
"

/-- 番号を一つ除いて詰め直す。 -/
Statement (n : ℕ) (p : Fin (n + 1)) : Nonempty (Fin n ≃ {x : Fin (n + 1) // x ≠ p}) := by
  Hint (strict := true) "全単射を Nonempty の証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨finSuccAboveEquiv {p}⟩`"
  exact ⟨finSuccAboveEquiv p⟩

NewDefinition finSuccAboveEquiv

Conclusion "
### 証明を振り返る
n + 1 個の番号からどの一つを除いても、残りには 0 から n 未満の番号を振り直せます。除く番号が端にある必要はありません。
"
