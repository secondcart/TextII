import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 9
Title "整数加法は代表元によらない"

Introduction "整数加法は代表元によらない。定義と既習の定理を一つずつ使いましょう。"

/-- 整数加法は代表元によらない。 -/
Statement (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q') := by
  Hint "第一の代表元の等式です。"
  Hint (hidden := true) "入力例：`change p.1 + p'.2 = p.2 + p'.1 at hp`。変数名は画面に合わせてください。"
  change p.1 + p'.2 = p.2 + p'.1 at hp
  Hint "第二の代表元の等式です。"
  Hint (hidden := true) "入力例：`change q.1 + q'.2 = q.2 + q'.1 at hq`。変数名は画面に合わせてください。"
  change q.1 + q'.2 = q.2 + q'.1 at hq
  Hint "出力の同値関係を展開します。"
  Hint (hidden := true) "入力例：`change (p.1 + q.1) + (p'.2 + q'.2) = (p.2 + q.2) + (p'.1 + q'.1)`。変数名は画面に合わせてください。"
  change (p.1 + q.1) + (p'.2 + q'.2) = (p.2 + q.2) + (p'.1 + q'.1)
  Hint "二つの等式を足して整理します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewDefinition TextII.intAddPair
NewTheorem TextII.intExampleTwo

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 第一の代表元の等式です。 Lean：`change p.1 + p'.2 = p.2 + p'.1 at hp`\n2. 定義上等しい具体的な式に読み替える。 第二の代表元の等式です。 Lean：`change q.1 + q'.2 = q.2 + q'.1 at hq`\n3. 定義上等しい具体的な式に読み替える。 出力の同値関係を展開します。 Lean：`change (p.1 + q.1) + (p'.2 + q'.2) = (p.2 + q.2) + (p'.1 + q'.1)`\n4. 整数・自然数の線形算術を確認する。 二つの等式を足して整理します。 Lean：`omega`"
