import Game.Topics.Relations

World "Relations"
Level 14
Title "自然数の順序：反対称性"

Introduction "a ≤ b と b ≤ a が同時に成立すれば a = b です。"

/-- 自然数の順序：反対称性。表示された命題を証明してください。 -/
Statement : TextII.RelAntisymm TextII.leRel := by
  Hint "反対称性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelAntisymm`。変数名は画面に合わせてください。"
  unfold TextII.RelAntisymm
  Hint "双方向の関係を仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab hba`。変数名は画面に合わせてください。"
  intro a b hab hba
  Hint "hab を不等式に変換します。"
  Hint (hidden := true) "入力例：`change a ≤ b at hab`。変数名は画面に合わせてください。"
  change a ≤ b at hab
  Hint "hba も不等式に変換します。"
  Hint (hidden := true) "入力例：`change b ≤ a at hba`。変数名は画面に合わせてください。"
  change b ≤ a at hba
  Hint "不等号の反対称性を表す定理を使います。"
  Hint (hidden := true) "入力例：`exact le_antisymm hab hba`。変数名は画面に合わせてください。"
  exact le_antisymm hab hba

NewTheorem le_antisymm

Conclusion "対称性は不成立ですが、反対称性は成立します。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 反対称性の定義を展開します。 Lean：`unfold TextII.RelAntisymm`\n2. 仮定を置くか、任意の対象を固定する。 双方向の関係を仮定します。 Lean：`intro a b hab hba`\n3. 定義上等しい具体的な式に読み替える。 hab を不等式に変換します。 Lean：`change a ≤ b at hab`\n4. 定義上等しい具体的な式に読み替える。 hba も不等式に変換します。 Lean：`change b ≤ a at hba`\n5. 得られた証明を現在の結論に適用する。 不等号の反対称性を表す定理を使います。 Lean：`exact le_antisymm hab hba`"
