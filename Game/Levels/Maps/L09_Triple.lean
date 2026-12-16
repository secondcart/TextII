import Game.Topics.Maps

World "Maps"
Level 9
Title "有限列を写像として表す"

Introduction "triple : Fin 3 → ℕ は列 (10,11,12) です。添字1は第二項を指します。"

/-- 有限列を写像として表す。表示された命題を証明してください。 -/
Statement : TextII.triple 1 = 11 := by
  Hint "有限列の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.triple`。変数名は画面に合わせてください。"
  unfold TextII.triple
  Hint "有限型の値を計算します。"
  Hint (hidden := true) "入力例：`decide`。変数名は画面に合わせてください。"
  decide

NewDefinition TextII.triple

Conclusion "長さ n の列は Fin n からの写像です。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 有限列の定義を展開します。 Lean：`unfold TextII.triple`\n2. 決定可能な命題を計算で確認する。 有限型の値を計算します。 Lean：`decide`"
