import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 39
Title "濃度の比較：反対称性に対応する性質"

Introduction "二方向の単射から得られるのは集合の等号ではなく、濃度の一致です。"

/-- 濃度の比較：反対称性に対応する性質。 -/
Statement {α β : Type*} (hab : TextII.SizeLE α β) (hba : TextII.SizeLE β α) : TextII.SameSize α β := by
  Hint "α から β への単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases hab with ⟨f⟩`。変数名は画面に合わせてください。"
  rcases hab with ⟨f⟩
  Hint "β から α への単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases hba with ⟨g⟩`。変数名は画面に合わせてください。"
  rcases hba with ⟨g⟩
  Hint "定理18.3から全単射を得ます。"
  Hint (hidden := true) "入力例：`rcases TextII.schroederBernstein f g f.injective g.injective with ⟨h, hh⟩`。変数名は画面に合わせてください。"
  rcases TextII.schroederBernstein f g f.injective g.injective with ⟨h, hh⟩
  Hint "濃度の一致を示す全単射を作ります。"
  Hint (hidden := true) "入力例：`exact ⟨Equiv.ofBijective h hh⟩`。変数名は画面に合わせてください。"
  exact ⟨Equiv.ofBijective h hh⟩

NewTheorem TextII.sizeLETrans

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 α から β への単射を取り出します。 Lean：`rcases hab with ⟨f⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 β から α への単射を取り出します。 Lean：`rcases hba with ⟨g⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 定理18.3から全単射を得ます。 Lean：`rcases TextII.schroederBernstein f g f.injective g.injective with ⟨h, hh⟩`\n4. 得られた証明を現在の結論に適用する。 濃度の一致を示す全単射を作ります。 Lean：`exact ⟨Equiv.ofBijective h hh⟩`"
