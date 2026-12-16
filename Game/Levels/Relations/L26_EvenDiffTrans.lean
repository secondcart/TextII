import Game.Topics.Relations

World "Relations"
Level 26
Title "演習10.2(4)：推移性"

Introduction "a-b = 2*k, b-c = 2*l なら a-c = 2*(k+l) です。整除関係の推移性と比較してください。"

/-- 演習10.2(4)：推移性。表示された命題を証明してください。 -/
Statement : TextII.RelTrans TextII.evenDiff := by
  Hint "推移性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelTrans`。変数名は画面に合わせてください。"
  unfold TextII.RelTrans
  Hint "三つの整数と二つの関係を導入します。"
  Hint (hidden := true) "入力例：`intro a b c hab hbc`。変数名は画面に合わせてください。"
  intro a b c hab hbc
  Hint "a-b = 2*k を満たす k を取り出します。"
  Hint (hidden := true) "入力例：`rcases hab with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases hab with ⟨k, hk⟩
  Hint "b-c = 2*l を満たす l を取り出します。"
  Hint (hidden := true) "入力例：`rcases hbc with ⟨l, hl⟩`。変数名は画面に合わせてください。"
  rcases hbc with ⟨l, hl⟩
  Hint "結論を存在命題に展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.evenDiff`。変数名は画面に合わせてください。"
  unfold TextII.evenDiff
  Hint "二つの差を足すので新しい証人 k+l を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨k + l, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨k + l, ?_⟩
  Hint "hk,hl から a-c = 2*(k+l) を線形算術で証明します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.evenDiffNotAntisymm

Conclusion "推移性は成立します。整除では証人の積、偶数差では証人の和を使いました。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 推移性の定義を展開します。 Lean：`unfold TextII.RelTrans`\n2. 仮定を置くか、任意の対象を固定する。 三つの整数と二つの関係を導入します。 Lean：`intro a b c hab hbc`\n3. 仮定を分解し、必要な証人や条件を取り出す。 a-b = 2*k を満たす k を取り出します。 Lean：`rcases hab with ⟨k, hk⟩`\n4. 仮定を分解し、必要な証人や条件を取り出す。 b-c = 2*l を満たす l を取り出します。 Lean：`rcases hbc with ⟨l, hl⟩`\n5. 定義を展開する。 結論を存在命題に展開します。 Lean：`unfold TextII.evenDiff`\n6. 現在のゴールに対応する証明操作を行う。 二つの差を足すので新しい証人 k+l を選びます。 Lean：`refine ⟨k + l, ?_⟩`\n7. 整数・自然数の線形算術を確認する。 hk,hl から a-c = 2*(k+l) を線形算術で証明します。 Lean：`omega`"
