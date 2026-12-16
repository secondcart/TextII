import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 3
Title "3を法とする合同：不成立"

Introduction "1-2 は3の倍数ではありません。合同と仮定して矛盾を導きます。"

/-- 3を法とする合同：不成立。表示された命題を証明してください。 -/
Statement : ¬ TextII.modRel 3 1 2 := by
  Hint "1 と 2 が合同と仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "1-2=3*k を満たす整数を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨k, hk⟩
  Hint "このような整数 k は存在しません。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


Conclusion "合同でないことも存在命題の否定として証明できます。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 1 と 2 が合同と仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 1-2=3*k を満たす整数を取り出します。 Lean：`rcases h with ⟨k, hk⟩`\n3. 整数・自然数の線形算術を確認する。 このような整数 k は存在しません。 Lean：`omega`"
