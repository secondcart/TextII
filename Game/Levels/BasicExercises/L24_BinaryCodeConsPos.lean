import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 24
Title "空でない列の符号は正"

Introduction "空列だけが符号0になる理由を確認します。"

/-- 空でない列の符号は正。 -/
Statement (b : Bool) (l : List Bool) : 0 < TextII.binaryCode (b :: l) := by
  Hint "先頭のビットで場合分けします。"
  cases b
  Hint "falseの再帰規則を展開します。"
  change 0 < 2 * TextII.binaryCode l + 1
  Hint "自然数の符号に1を足すので正です。"
  omega
  Hint "trueの再帰規則を展開します。"
  change 0 < 2 * TextII.binaryCode l + 2
  Hint "自然数の符号に2を足すので正です。"
  omega

NewTheorem TextII.binaryCodeExample

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
