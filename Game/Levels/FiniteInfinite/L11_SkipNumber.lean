import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 11
Title "番号を一つ除いて詰め直す"

Introduction "finSuccAboveEquiv p は Fin n から Fin (n+1) の p を除いた部分型への全単射です。教科書の番号を詰める写像はその逆向きです。"

/-- 番号を一つ除いて詰め直す。 -/
Statement (n : ℕ) (p : Fin (n + 1)) : Nonempty (Fin n ≃ {x : Fin (n + 1) // x ≠ p}) := by
  Hint "全単射を Nonempty の証人にします。"
  Hint (hidden := true) "入力例：`exact ⟨finSuccAboveEquiv p⟩`。変数名は画面に合わせてください。"
  exact ⟨finSuccAboveEquiv p⟩

NewDefinition finSuccAboveEquiv

Conclusion "どの番号を除いても一つ少ない番号の集合になります。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 全単射を Nonempty の証人にします。 Lean：`exact ⟨finSuccAboveEquiv p⟩`"
