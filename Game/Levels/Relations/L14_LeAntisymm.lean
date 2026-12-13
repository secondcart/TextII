import Game.Topics.Relations

World "Relations"
Level 14
Title "自然数の順序：反対称性"

Introduction "a ≤ b と b ≤ a が同時に成立すれば a = b です。"

/-- 自然数の順序：反対称性。表示された命題を証明してください。 -/
Statement : TextII.RelAntisymm TextII.leRel := by
  Hint "反対称性の定義を展開します。"
  unfold TextII.RelAntisymm
  Hint "双方向の関係を仮定します。"
  intro a b hab hba
  Hint "hab を不等式に変換します。"
  change a ≤ b at hab
  Hint "hba も不等式に変換します。"
  change b ≤ a at hba
  Hint "不等号の反対称性を表す定理を使います。"
  exact le_antisymm hab hba

NewTheorem le_antisymm

Conclusion "対称性は不成立ですが、反対称性は成立します。"
