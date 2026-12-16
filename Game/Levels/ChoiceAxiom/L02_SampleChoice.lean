import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 2
Title "有限集合族から具体的に選ぶ"

Introduction "講座の簡略例に従い、二つの集合から具体的に1と3を選びます。一般の選択原理は必要ありません。"

/-- 有限集合族から具体的に選ぶ。 -/
Statement : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue := by
  Hint "任意の添字を取ります。"
  Hint (hidden := true) "入力例：`intro i`。変数名は画面に合わせてください。"
  intro i
  Hint "Bool の二つの値に分けます。"
  Hint (hidden := true) "入力例：`cases i`。変数名は画面に合わせてください。"
  cases i
  Hint "false の場合の所属を具体的に確認します。"
  Hint (hidden := true) "入力例：`simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]`。変数名は画面に合わせてください。"
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]
  Hint "true の場合の所属も確認します。"
  Hint (hidden := true) "入力例：`simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]`。変数名は画面に合わせてください。"
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]

NewDefinition TextII.sampleChoiceFamily TextII.sampleChoiceValue
NewTheorem TextII.choiceMem

Conclusion "有限集合族から具体的に選ぶを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の添字を取ります。 Lean：`intro i`\n2. 現在のゴールに対応する証明操作を行う。 Bool の二つの値に分けます。 Lean：`cases i`\n3. 指定された規則で式を簡約する。 false の場合の所属を具体的に確認します。 Lean：`simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]`\n4. 指定された規則で式を簡約する。 true の場合の所属も確認します。 Lean：`simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]`"
