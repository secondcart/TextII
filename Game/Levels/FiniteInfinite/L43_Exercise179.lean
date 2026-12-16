import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 43
Title "演習17.9：Fin n への適用"

Introduction "有限型一般について証明した定理を Fin n に適用します。"

/-- 演習17.9：Fin n への適用。 -/
Statement (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) : Function.Surjective f := by
  Hint "Fin n の有限性は型クラスから推論されます。"
  Hint (hidden := true) "入力例：`exact TextII.finiteSelfSurjective f hf`。変数名は画面に合わせてください。"
  exact TextII.finiteSelfSurjective f hf

NewTheorem TextII.finiteSelfSurjective

Conclusion "n=0 の場合も含めて成立します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 Fin n の有限性は型クラスから推論されます。 Lean：`exact TextII.finiteSelfSurjective f hf`"
