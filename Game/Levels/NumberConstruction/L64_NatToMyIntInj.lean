import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 64
Title "自然数から自作整数への単射"

Introduction "自然数から自作整数への単射。定義と既習の定理を一つずつ使いましょう。"

/-- 自然数から自作整数への単射。 -/
Statement : Function.Injective TextII.natToMyInt := by
  Hint "二つの像の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro n m h`。変数名は画面に合わせてください。"
  intro n m h
  Hint (strict := true) "同値関係に戻します。"
  Hint (hidden := true) "入力例：`have hr := TextII.intRelOfMkEq (n, 0) (m, 0) h`。変数名は画面に合わせてください。"
  have hr := TextII.intRelOfMkEq (n, 0) (m, 0) h
  Hint "自然数の等式を展開します。"
  Hint (hidden := true) "入力例：`change n + 0 = 0 + m at hr`。変数名は画面に合わせてください。"
  change n + 0 = 0 + m at hr
  Hint "結論を得ます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewDefinition TextII.natToMyInt
NewTheorem TextII.sqrtCutNoSup

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの像の等号を仮定します。 Lean：`intro n m h`\n2. 後で利用する中間結果を証明する。 同値関係に戻します。 Lean：`have hr := TextII.intRelOfMkEq (n, 0) (m, 0) h`\n3. 定義上等しい具体的な式に読み替える。 自然数の等式を展開します。 Lean：`change n + 0 = 0 + m at hr`\n4. 整数・自然数の線形算術を確認する。 結論を得ます。 Lean：`omega`"
