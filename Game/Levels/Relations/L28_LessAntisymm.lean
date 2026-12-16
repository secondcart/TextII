import Game.Topics.Relations

World "Relations"
Level 28
Title "補充演習：厳密な大小関係の反対称性"

Introduction "厳密な大小関係も反対称的です。a < b と b < a は同時に成立しないためです。対称性の否定とは異なることを確認します。"

/-- 補充演習：厳密な大小関係の反対称性。表示された命題を証明してください。 -/
Statement : TextII.RelAntisymm TextII.lessRel := by
  Hint "反対称性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelAntisymm`。変数名は画面に合わせてください。"
  unfold TextII.RelAntisymm
  Hint "双方向の厳密な大小関係を仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab hba`。変数名は画面に合わせてください。"
  intro a b hab hba
  Hint "hab を不等式にします。"
  Hint (hidden := true) "入力例：`change a < b at hab`。変数名は画面に合わせてください。"
  change a < b at hab
  Hint "hba も不等式にします。"
  Hint (hidden := true) "入力例：`change b < a at hba`。変数名は画面に合わせてください。"
  change b < a at hba
  Hint "二つの不等式が矛盾するので結論を導けます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


Conclusion "仮定が同時に成立し得ない含意は真です。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 反対称性の定義を展開します。 Lean：`unfold TextII.RelAntisymm`\n2. 仮定を置くか、任意の対象を固定する。 双方向の厳密な大小関係を仮定します。 Lean：`intro a b hab hba`\n3. 定義上等しい具体的な式に読み替える。 hab を不等式にします。 Lean：`change a < b at hab`\n4. 定義上等しい具体的な式に読み替える。 hba も不等式にします。 Lean：`change b < a at hba`\n5. 整数・自然数の線形算術を確認する。 二つの不等式が矛盾するので結論を導けます。 Lean：`omega`"
