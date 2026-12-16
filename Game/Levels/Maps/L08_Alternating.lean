import Game.Topics.Maps

World "Maps"
Level 8
Title "無限列を写像として表す"

Introduction "無限列は自然数から値の型への写像です。Leanの添字は0始まりです。alternating は偶数番目に0、奇数番目に1を返します。"

/-- 無限列を写像として表す。表示された命題を証明してください。 -/
Statement (n : ℕ) (h : n % 2 = 0) : TextII.alternating n = 0 := by
  Hint "交互に0と1を返す写像の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.alternating`。変数名は画面に合わせてください。"
  unfold TextII.alternating
  Hint "仮定を使い条件分岐を簡約します。"
  Hint (hidden := true) "入力例：`simp [h]`。変数名は画面に合わせてください。"
  simp [h]

NewDefinition TextII.alternating

Conclusion "添字 n に値を一つ対応させています。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 交互に0と1を返す写像の定義を展開します。 Lean：`unfold TextII.alternating`\n2. 指定された規則で式を簡約する。 仮定を使い条件分岐を簡約します。 Lean：`simp [h]`"
