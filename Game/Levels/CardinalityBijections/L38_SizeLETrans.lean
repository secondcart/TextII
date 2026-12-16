import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 38
Title "濃度の比較：推移性"

Introduction "二つの単射を合成することで、濃度の大小の推移性を示します。"

/-- 濃度の比較：推移性。 -/
Statement {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  Hint "α から β への単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases hab with ⟨f⟩`。変数名は画面に合わせてください。"
  rcases hab with ⟨f⟩
  Hint "β から γ への単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases hbc with ⟨g⟩`。変数名は画面に合わせてください。"
  rcases hbc with ⟨g⟩
  Hint "合成写像を証人として選びます。"
  Hint (hidden := true) "入力例：`apply TextII.sizeLEOfInj (g ∘ f)`。変数名は画面に合わせてください。"
  apply TextII.sizeLEOfInj (g ∘ f)
  Hint "第16回で証明した単射同士の合成を使います。"
  Hint (hidden := true) "入力例：`exact TextII.compInjective f g f.injective g.injective`。変数名は画面に合わせてください。"
  exact TextII.compInjective f g f.injective g.injective

NewTheorem TextII.sizeLERefl

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 α から β への単射を取り出します。 Lean：`rcases hab with ⟨f⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 β から γ への単射を取り出します。 Lean：`rcases hbc with ⟨g⟩`\n3. 結論を導く定理の前提を新たな目標とする。 合成写像を証人として選びます。 Lean：`apply TextII.sizeLEOfInj (g ∘ f)`\n4. 得られた証明を現在の結論に適用する。 第16回で証明した単射同士の合成を使います。 Lean：`exact TextII.compInjective f g f.injective g.injective`"
