import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 29
Title "発展：有理数の乗法と第一代表元"

Introduction "発展：有理数の乗法と第一代表元。定義と既習の定理を一つずつ使いましょう。"

/-- 発展：有理数の乗法と第一代表元。 -/
Statement (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  Hint "仮定を展開します。"
  Hint (hidden := true) "入力例：`change p.1 * p'.2.val = p.2.val * p'.1 at hp`。変数名は画面に合わせてください。"
  change p.1 * p'.2.val = p.2.val * p'.1 at hp
  Hint "代表元の乗法を展開します。"
  Hint (hidden := true) "入力例：`change (p.1 * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.1)`。変数名は画面に合わせてください。"
  change (p.1 * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.1)
  Hint "仮定の交差積に第二の分子と分母を掛けます。"
  Hint (hidden := true) "入力例：`linear_combination (q.1 * q.2.val) * hp`。変数名は画面に合わせてください。"
  linear_combination (q.1 * q.2.val) * hp

NewDefinition TextII.ratMulPair
NewTheorem TextII.ratAddRespect

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 仮定を展開します。 Lean：`change p.1 * p'.2.val = p.2.val * p'.1 at hp`\n2. 定義上等しい具体的な式に読み替える。 代表元の乗法を展開します。 Lean：`change (p.1 * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.1)`\n3. 現在のゴールに対応する証明操作を行う。 仮定の交差積に第二の分子と分母を掛けます。 Lean：`linear_combination (q.1 * q.2.val) * hp`"
