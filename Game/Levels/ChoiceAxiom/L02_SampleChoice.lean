import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 2
Title "有限集合族から具体的に選ぶ"

Introduction "
このゲームの簡略例に従い、二つの集合から具体的に1と3を選びます。一般の選択原理は必要ありません。
"

/-- 有限集合族から具体的に選ぶ。 -/
Statement : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue := by
  Hint (strict := true) "任意の添字を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro i`"
  intro i
  Hint (strict := true) "Bool の二つの値に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {i}`"
  cases i
  Hint (strict := true) "false の場合の所属を具体的に確認します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]`"
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]
  Hint (strict := true) "true の場合の所属も確認します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]`"
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]

NewDefinition TextII.sampleChoiceFamily TextII.sampleChoiceValue
NewTheorem TextII.choiceMem

Conclusion "
### 証明を振り返る
false に対しては {1, 4} から 1 を、true に対しては {2, 3, 5} から 3 を選びました。添字はこの二つで尽くされます。
"
