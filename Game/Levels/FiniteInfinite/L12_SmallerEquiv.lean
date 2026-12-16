import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 12
Title "帰納法の準備：一つ小さい全単射"

Introduction "三つの全単射を合成します。e.trans d は e を適用してから d を適用する合成です。Fin.last m と e (Fin.last m) を取り除きます。"

/-- 帰納法の準備：一つ小さい全単射。 -/
Statement (m n : ℕ) (e : Fin (m + 1) ≃ Fin (n + 1)) : Nonempty (Fin m ≃ Fin n) := by
  Hint "一つ小さい全単射を証人にします。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.smallerFinEquiv m n e⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.smallerFinEquiv m n e⟩

NewDefinition TextII.smallerFinEquiv

Conclusion "帰納法の仮定を使うために、両方を一つ小さくしました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 一つ小さい全単射を証人にします。 Lean：`exact ⟨TextII.smallerFinEquiv m n e⟩`"
