import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 11
Title "番号を一つ除いて詰め直す"

Introduction "
番号を途中で一つ抜いた後、隙間のない番号をどう振り直せますか。`finSuccAboveEquiv p` は p を飛ばす向きの対応です。詰め直すときはその逆写像を使います。
"

/-- 番号を一つ除いて詰め直す。 -/
Statement (n : ℕ) (p : Fin (n + 1)) : Nonempty (Fin n ≃ {x : Fin (n + 1) // x ≠ p}) := by
  Hint "全単射を `Nonempty` の証人にします。"
  Hint (hidden := true) "入力例　`exact ⟨finSuccAboveEquiv {p}⟩`"
  exact ⟨finSuccAboveEquiv p⟩

NewDefinition finSuccAboveEquiv

Conclusion "
### 証明を振り返る
どの番号を一つ抜いても、残りには 0 から n 未満の番号を振り直せます。例えば 0、1、2、3 から 1 を除くと、残った 0、2、3 に順に 0、1、2 を対応させます。
"
