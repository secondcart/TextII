import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 4
Title "任意の法についての反射性"

Introduction "3 に限らず任意の整数 d について証明します。前回の TextII.RelRefl を再利用します。"

/-- 任意の法についての反射性。表示された命題を証明してください。 -/
Statement (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  Hint "任意の整数 m を取ります。"
  Hint (hidden := true) "入力例：`intro m`。変数名は画面に合わせてください。"
  intro m
  Hint "合同関係の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.modRel`。変数名は画面に合わせてください。"
  unfold TextII.modRel
  Hint "m-m=d*0 となる証人 0 を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨0, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨0, ?_⟩
  Hint "整式の等式を証明します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring


Conclusion "証人は d の値によらず 0 です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の整数 m を取ります。 Lean：`intro m`\n2. 定義を展開する。 合同関係の定義を展開します。 Lean：`unfold TextII.modRel`\n3. 現在のゴールに対応する証明操作を行う。 m-m=d*0 となる証人 0 を選びます。 Lean：`refine ⟨0, ?_⟩`\n4. 環の演算規則で多項式の等式を確認する。 整式の等式を証明します。 Lean：`ring`"
