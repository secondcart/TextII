import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 20
Title "命題17.4：有限集合の部分集合は有限"

Introduction "有限型 α への単射を使って S の有限性を示します。講座と同様、補題17.3の帰納法ではなく既存の有限型の理論を利用します。"

/-- 命題17.4：有限集合の部分集合は有限。 -/
Statement {α : Type*} [Finite α] (S : Set α) : Finite S := by
  Hint "有限性の既存定理に包含写像と単射性を渡します。"
  Hint (hidden := true) "入力例：`exact Finite.of_injective (TextII.inclusion S) (TextII.inclusionInjective S)`。変数名は画面に合わせてください。"
  exact Finite.of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

NewTheorem TextII.inclusionInjective Finite.of_injective

Conclusion "終域が有限であることと単射性から定義域が有限になります。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 有限性の既存定理に包含写像と単射性を渡します。 Lean：`exact Finite.of_injective (TextII.inclusion S) (TextII.inclusionInjective S)`"
