import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 21
Title "例16.5：法2の商型の等号"

Introduction "法4で同値な代表元の出力は法2で等しくなります。"

/-- 例16.5：法2の商型の等号。 -/
Statement (a b : ℤ) (h : (TextII.modSetoid 4).r a b) : TextII.qmod 2 a = TextII.qmod 2 b := by
  Hint "同値性から商型の等号を得る Quotient.sound を適用します。"
  Hint (hidden := true) "入力例：`apply Quotient.sound`。変数名は画面に合わせてください。"
  apply Quotient.sound
  Hint "法2の合同関係を目標にします。"
  Hint (hidden := true) "入力例：`change TextII.modRel 2 a b`。変数名は画面に合わせてください。"
  change TextII.modRel 2 a b
  Hint "前問の定理に法4の合同を渡します。"
  Hint (hidden := true) "入力例：`exact TextII.mod4To2Rel a b h`。変数名は画面に合わせてください。"
  exact TextII.mod4To2Rel a b h

NewTheorem TextII.mod4To2Rel

Conclusion "指定された対応が代表元によらないことを証明しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 同値性から商型の等号を得る Quotient.sound を適用します。 Lean：`apply Quotient.sound`\n2. 定義上等しい具体的な式に読み替える。 法2の合同関係を目標にします。 Lean：`change TextII.modRel 2 a b`\n3. 得られた証明を現在の結論に適用する。 前問の定理に法4の合同を渡します。 Lean：`exact TextII.mod4To2Rel a b h`"
