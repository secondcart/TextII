import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 5
Title "命題18.2：推移性"

Introduction "二つの全単射を合成すると全単射です。e.trans d は d を e の後に適用します。"

/-- 命題18.2：推移性。 -/
Statement {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  Hint "α から β への全単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases hab with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases hab with ⟨e⟩
  Hint "β から γ への全単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases hbc with ⟨d⟩`。変数名は画面に合わせてください。"
  rcases hbc with ⟨d⟩
  Hint "合成した全単射を選びます。"
  Hint (hidden := true) "入力例：`exact ⟨e.trans d⟩`。変数名は画面に合わせてください。"
  exact ⟨e.trans d⟩

NewTheorem TextII.sameSizeSymm

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 α から β への全単射を取り出します。 Lean：`rcases hab with ⟨e⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 β から γ への全単射を取り出します。 Lean：`rcases hbc with ⟨d⟩`\n3. 得られた証明を現在の結論に適用する。 合成した全単射を選びます。 Lean：`exact ⟨e.trans d⟩`"
