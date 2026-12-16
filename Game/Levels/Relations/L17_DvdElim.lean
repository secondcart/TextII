import Game.Topics.Relations

World "Relations"
Level 17
Title "整数の整除関係：不成立"

Introduction "6 が 2 を割り切ると仮定し、整数 k が存在することに矛盾を導きます。"

/-- 整数の整除関係：不成立。表示された命題を証明してください。 -/
Statement : ¬ TextII.dvdRel 6 2 := by
  Hint "6 が 2 を割り切ると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "2 = 6*k を満たす整数 k を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨k, hk⟩
  Hint "定数倍を含む整数の等式に矛盾があるので omega を使います。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


Conclusion "omega は整数の線形算術に使えます。変数どうしの積を一般に解くものではありません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 6 が 2 を割り切ると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 2 = 6*k を満たす整数 k を取り出します。 Lean：`rcases h with ⟨k, hk⟩`\n3. 整数・自然数の線形算術を確認する。 定数倍を含む整数の等式に矛盾があるので omega を使います。 Lean：`omega`"
