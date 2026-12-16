import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 20
Title "有理数の関係：対称性"

Introduction "linear_combination は等式の左辺と右辺の差を指定した係数倍して足す操作です。ここでは仮定の差の符号を反転します。"

/-- 有理数の関係：対称性。 -/
Statement (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  Hint "仮定を展開します。"
  Hint (hidden := true) "入力例：`change p.1 * q.2.val = p.2.val * q.1 at h`。変数名は画面に合わせてください。"
  change p.1 * q.2.val = p.2.val * q.1 at h
  Hint "目標を展開します。"
  Hint (hidden := true) "入力例：`change q.1 * p.2.val = q.2.val * p.1`。変数名は画面に合わせてください。"
  change q.1 * p.2.val = q.2.val * p.1
  Hint "仮定の両辺の差の符号を反転させます。"
  Hint (hidden := true) "入力例：`linear_combination -h`。変数名は画面に合わせてください。"
  linear_combination -h

NewTactic «linear_combination»
NewTheorem TextII.ratRelRefl

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 仮定を展開します。 Lean：`change p.1 * q.2.val = p.2.val * q.1 at h`\n2. 定義上等しい具体的な式に読み替える。 目標を展開します。 Lean：`change q.1 * p.2.val = q.2.val * p.1`\n3. 現在のゴールに対応する証明操作を行う。 仮定の両辺の差の符号を反転させます。 Lean：`linear_combination -h`"
