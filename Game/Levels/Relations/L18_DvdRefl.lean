import Game.Topics.Relations

World "Relations"
Level 18
Title "整数の整除関係：反射性"

Introduction "任意の整数 a について a = a*1 です。0 も含めて成立します。"

/-- 整数の整除関係：反射性。表示された命題を証明してください。 -/
Statement : TextII.RelRefl TextII.dvdRel := by
  Hint "反射性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelRefl`。変数名は画面に合わせてください。"
  unfold TextII.RelRefl
  Hint "任意の整数 a を取ります。"
  Hint (hidden := true) "入力例：`intro a`。変数名は画面に合わせてください。"
  intro a
  Hint "整除の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.dvdRel`。変数名は画面に合わせてください。"
  unfold TextII.dvdRel
  Hint "証人として 1 を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨1, ?_⟩
  Hint "a = a*1 を整式の計算で証明します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring


Conclusion "反射性のための証人はいつも 1 です。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 反射性の定義を展開します。 Lean：`unfold TextII.RelRefl`\n2. 仮定を置くか、任意の対象を固定する。 任意の整数 a を取ります。 Lean：`intro a`\n3. 定義を展開する。 整除の定義を展開します。 Lean：`unfold TextII.dvdRel`\n4. 現在のゴールに対応する証明操作を行う。 証人として 1 を選びます。 Lean：`refine ⟨1, ?_⟩`\n5. 環の演算規則で多項式の等式を確認する。 a = a*1 を整式の計算で証明します。 Lean：`ring`"
