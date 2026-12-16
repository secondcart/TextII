import Game.Topics.Relations

World "Relations"
Level 23
Title "演習10.2(1)：反射性"

Introduction "a-a は常に偶数です。定義に従って証人を構成しましょう。"

/-- 演習10.2(1)：反射性。表示された命題を証明してください。 -/
Statement : TextII.RelRefl TextII.evenDiff := by
  Hint "反射性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelRefl`。変数名は画面に合わせてください。"
  unfold TextII.RelRefl
  Hint "任意の整数 a を取ります。"
  Hint (hidden := true) "入力例：`intro a`。変数名は画面に合わせてください。"
  intro a
  Hint "差が偶数という条件を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.evenDiff`。変数名は画面に合わせてください。"
  unfold TextII.evenDiff
  Hint "a-a = 2*0 なので証人は 0 です。"
  Hint (hidden := true) "入力例：`refine ⟨0, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨0, ?_⟩
  Hint "残った等式を証明します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring


Conclusion "反射性は成立します。証人は 0 です。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 反射性の定義を展開します。 Lean：`unfold TextII.RelRefl`\n2. 仮定を置くか、任意の対象を固定する。 任意の整数 a を取ります。 Lean：`intro a`\n3. 定義を展開する。 差が偶数という条件を展開します。 Lean：`unfold TextII.evenDiff`\n4. 現在のゴールに対応する証明操作を行う。 a-a = 2*0 なので証人は 0 です。 Lean：`refine ⟨0, ?_⟩`\n5. 環の演算規則で多項式の等式を確認する。 残った等式を証明します。 Lean：`ring`"
