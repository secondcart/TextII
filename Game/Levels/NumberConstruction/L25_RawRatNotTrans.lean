import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 25
Title "演習26.3(3)-B：分母零を許すと推移性が壊れる"

Introduction "演習26.3(3)-B：分母零を許すと推移性が壊れる。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(3)-B：分母零を許すと推移性が壊れる。 -/
Statement : ¬ TextII.RelTrans TextII.rawRatRel := by
  Hint "推移性を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "二つの関係から第三の関係が従うはずです。"
  Hint (hidden := true) "入力例：`have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond`。変数名は画面に合わせてください。"
  have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond
  Hint "しかし交差積は異なります。"
  Hint (hidden := true) "入力例：`change (1 : ℤ) * 1 = 1 * 2 at he`。変数名は画面に合わせてください。"
  change (1 : ℤ) * 1 = 1 * 2 at he
  Hint "数値の矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at he`。変数名は画面に合わせてください。"
  norm_num at he

NewTheorem TextII.rawRatSecond

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 推移性を仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 二つの関係から第三の関係が従うはずです。 Lean：`have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond`\n3. 定義上等しい具体的な式に読み替える。 しかし交差積は異なります。 Lean：`change (1 : ℤ) * 1 = 1 * 2 at he`\n4. 具体的な数値を計算する。 数値の矛盾です。 Lean：`norm_num at he`"
