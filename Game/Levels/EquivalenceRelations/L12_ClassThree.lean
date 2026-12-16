import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 12
Title "合同な整数の同値類は等しい"

Introduction "3 と 0 は3を法として合同です。命題11.4(2)を使い、集合の等号を整数の等式へ帰着します。"

/-- 合同な整数の同値類は等しい。表示された命題を証明してください。 -/
Statement : TextII.eqClass (TextII.modRel 3) 3 = TextII.eqClass (TextII.modRel 3) 0 := by
  Hint "同値性から同値類の等号を導く方向を使います。"
  Hint (hidden := true) "入力例：`apply (TextII.classEqIff (TextII.modRelEquiv 3) 3 0).mp`。変数名は画面に合わせてください。"
  apply (TextII.classEqIff (TextII.modRelEquiv 3) 3 0).mp
  Hint "3-0=3*1 なので証人は1です。"
  Hint (hidden := true) "入力例：`refine ⟨1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨1, ?_⟩
  Hint "等式を数値計算で確認します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewTheorem TextII.classEqIff TextII.modRelEquiv

Conclusion "異なる代表元が同じ同値類を表すことを証明しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 同値性から同値類の等号を導く方向を使います。 Lean：`apply (TextII.classEqIff (TextII.modRelEquiv 3) 3 0).mp`\n2. 現在のゴールに対応する証明操作を行う。 3-0=3*1 なので証人は1です。 Lean：`refine ⟨1, ?_⟩`\n3. 具体的な数値を計算する。 等式を数値計算で確認します。 Lean：`norm_num`"
