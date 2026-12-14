import Game.Topics.Maps

World "Maps"
Level 9
Title "有限列を写像として表す"

Introduction "triple : Fin 3 → ℕ は列 (10,11,12) です。添字1は第二項を指します。"

/-- 有限列を写像として表す。表示された命題を証明してください。 -/
Statement : TextII.triple 1 = 11 := by
  Hint "有限列の定義を展開します。"
  unfold TextII.triple
  Hint "有限型の値を計算します。"
  decide

NewDefinition TextII.triple

Conclusion "長さ n の列は Fin n からの写像です。"
