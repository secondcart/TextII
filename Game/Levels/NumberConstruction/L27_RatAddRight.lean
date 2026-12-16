import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 27
Title "発展：有理数の加法と第二代表元"

Introduction "発展：有理数の加法と第二代表元。定義と既習の定理を一つずつ使いましょう。"

/-- 発展：有理数の加法と第二代表元。 -/
Statement (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  Hint "第二代表元の仮定を展開します。"
  Hint (hidden := true) "入力例：`change q.1 * q'.2.val = q.2.val * q'.1 at hq`。変数名は画面に合わせてください。"
  change q.1 * q'.2.val = q.2.val * q'.1 at hq
  Hint "目標を展開します。"
  Hint (hidden := true) "入力例：`change (p.1 * q.2.val + p.2.val * q.1) * (p.2.val * q'.2.val) = (p.2.val * q.2.val) * (p.1 * q'.2.val + p.2.val * q'.1)`。変数名は画面に合わせてください。"
  change (p.1 * q.2.val + p.2.val * q.1) * (p.2.val * q'.2.val) = (p.2.val * q.2.val) * (p.1 * q'.2.val + p.2.val * q'.1)
  Hint "第一の分母の平方を掛けた等式です。"
  Hint (hidden := true) "入力例：`linear_combination (p.2.val ^ 2) * hq`。変数名は画面に合わせてください。"
  linear_combination (p.2.val ^ 2) * hq

NewTheorem TextII.ratAddLeft

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 第二代表元の仮定を展開します。 Lean：`change q.1 * q'.2.val = q.2.val * q'.1 at hq`\n2. 定義上等しい具体的な式に読み替える。 目標を展開します。 Lean：`change (p.1 * q.2.val + p.2.val * q.1) * (p.2.val * q'.2.val) = (p.2.val * q.2.val) * (p.1 * q'.2.val + p.2.val * q'.1)`\n3. 現在のゴールに対応する証明操作を行う。 第一の分母の平方を掛けた等式です。 Lean：`linear_combination (p.2.val ^ 2) * hq`"
