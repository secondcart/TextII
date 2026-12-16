import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 31
Title "有理数の乗法は代表元によらない"

Introduction "有理数の乗法は代表元によらない。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の乗法は代表元によらない。 -/
Statement (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  Hint "中間の代表元を指定します。"
  Hint (hidden := true) "入力例：`apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _`。変数名は画面に合わせてください。"
  apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _
  Hint "第一代表元を変えます。"
  Hint (hidden := true) "入力例：`exact TextII.ratMulLeft p p' q hp`。変数名は画面に合わせてください。"
  exact TextII.ratMulLeft p p' q hp
  Hint "第二代表元を変えます。"
  Hint (hidden := true) "入力例：`exact TextII.ratMulRight p' q q' hq`。変数名は画面に合わせてください。"
  exact TextII.ratMulRight p' q q' hq

NewTheorem TextII.ratMulRight

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 中間の代表元を指定します。 Lean：`apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _`\n2. 得られた証明を現在の結論に適用する。 第一代表元を変えます。 Lean：`exact TextII.ratMulLeft p p' q hp`\n3. 得られた証明を現在の結論に適用する。 第二代表元を変えます。 Lean：`exact TextII.ratMulRight p' q q' hq`"
