import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 2
Title "有限集合族から具体的に選ぶ"

Introduction "講座の簡略例に従い、二つの集合から具体的に1と3を選びます。一般の選択原理は必要ありません。"

/-- 有限集合族から具体的に選ぶ。 -/
Statement : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue := by
  Hint "任意の添字を取ります。"
  intro i
  Hint "Bool の二つの値に分けます。"
  cases i
  Hint "false の場合の所属を具体的に確認します。"
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]
  Hint "true の場合の所属も確認します。"
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]

NewDefinition TextII.sampleChoiceFamily TextII.sampleChoiceValue
NewTheorem TextII.choiceMem

Conclusion "有限集合族から具体的に選ぶを証明できました。"
