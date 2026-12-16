import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 26
Title "発展：有理数の加法と第一代表元"

Introduction "発展：有理数の加法と第一代表元。定義と既習の定理を一つずつ使いましょう。"

/-- 発展：有理数の加法と第一代表元。 -/
Statement (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  Hint "仮定の交差積を展開します。"
  Hint (hidden := true) "入力例：`change p.1 * p'.2.val = p.2.val * p'.1 at hp`。変数名は画面に合わせてください。"
  change p.1 * p'.2.val = p.2.val * p'.1 at hp
  Hint "加法の代表元を展開します。"
  Hint (hidden := true) "入力例：`change (p.1 * q.2.val + p.2.val * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.2.val + p'.2.val * q.1)`。変数名は画面に合わせてください。"
  change (p.1 * q.2.val + p.2.val * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.2.val + p'.2.val * q.1)
  Hint "差は仮定の等式の差に分母の平方を掛けたものです。"
  Hint (hidden := true) "入力例：`linear_combination (q.2.val ^ 2) * hp`。変数名は画面に合わせてください。"
  linear_combination (q.2.val ^ 2) * hp

NewDefinition TextII.ratAddPair
NewTheorem TextII.rawRatNotTrans

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 仮定の交差積を展開します。 Lean：`change p.1 * p'.2.val = p.2.val * p'.1 at hp`\n2. 定義上等しい具体的な式に読み替える。 加法の代表元を展開します。 Lean：`change (p.1 * q.2.val + p.2.val * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.2.val + p'.2.val * q.1)`\n3. 現在のゴールに対応する証明操作を行う。 差は仮定の等式の差に分母の平方を掛けたものです。 Lean：`linear_combination (q.2.val ^ 2) * hp`"
