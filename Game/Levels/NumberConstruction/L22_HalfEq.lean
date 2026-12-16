import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 22
Title "演習26.3(3)-A：1/2と2/4の一致"

Introduction "ratSetoid は非零分母に制限した同値関係をまとめます。MyRat はその商型です。"

/-- 演習26.3(3)-A：1/2と2/4の一致。 -/
Statement : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  Hint "同値関係に帰着します。"
  Hint (hidden := true) "入力例：`apply Quotient.sound`。変数名は画面に合わせてください。"
  apply Quotient.sound
  Hint "交差積を明示します。"
  Hint (hidden := true) "入力例：`change (1 : ℤ) * 4 = 2 * 2`。変数名は画面に合わせてください。"
  change (1 : ℤ) * 4 = 2 * 2
  Hint "整数の計算です。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition TextII.MyRat TextII.frac TextII.ratSetoid TextII.mkRat
NewTheorem TextII.ratRelTrans

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 同値関係に帰着します。 Lean：`apply Quotient.sound`\n2. 定義上等しい具体的な式に読み替える。 交差積を明示します。 Lean：`change (1 : ℤ) * 4 = 2 * 2`\n3. 具体的な数値を計算する。 整数の計算です。 Lean：`norm_num`"
