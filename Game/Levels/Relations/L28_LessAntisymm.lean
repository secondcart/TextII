import Game.Topics.Relations

World "Relations"
Level 28
Title "補充演習：厳密な大小関係の反対称性"

Introduction "厳密な大小関係も反対称的です。a < b と b < a は同時に成立しないためです。対称性の否定とは異なることを確認します。"

/-- 補充演習：厳密な大小関係の反対称性。表示された命題を証明してください。 -/
Statement : TextII.RelAntisymm TextII.lessRel := by
  Hint "反対称性の定義を展開します。"
  unfold TextII.RelAntisymm
  Hint "双方向の厳密な大小関係を仮定します。"
  intro a b hab hba
  Hint "hab を不等式にします。"
  change a < b at hab
  Hint "hba も不等式にします。"
  change b < a at hba
  Hint "二つの不等式が矛盾するので結論を導けます。"
  omega


Conclusion "仮定が同時に成立し得ない含意は真です。"
