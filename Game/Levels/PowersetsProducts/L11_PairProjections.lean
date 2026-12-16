import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 11
Title "順序対の二つの成分"

Introduction "順序対は位置を区別します。第一成分と第二成分は異なる型でも構いません。今回は自然数と Bool の組です。"

/-- 順序対の二つの成分。表示された命題を証明してください。 -/
Statement : ((3, true) : ℕ × Bool).1 = 3 ∧ ((3, true) : ℕ × Bool).2 = true := by
  Hint "二つの成分についての等号を別々に示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "第一成分を取り出せば 3 です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl
  Hint "第二成分を取り出せば true です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem TextII.powersetCard

Conclusion "p.1 と p.2 は順序対の成分を取り出します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二つの成分についての等号を別々に示します。 Lean：`constructor`\n2. 両辺が定義上等しいことを確認する。 第一成分を取り出せば 3 です。 Lean：`rfl`\n3. 両辺が定義上等しいことを確認する。 第二成分を取り出せば true です。 Lean：`rfl`"
