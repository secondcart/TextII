import Game.Topics.Inference

World "Inference"
Level 19
Title "演習5.2(1b)：Prop 上の同値を証明する"

Introduction "
前問では Bool による真理値表を確認しました。ここでは任意の命題 P、Q について同値の証明を与えます。第3ワールドで証明した `TextII.impAsOr P Q` を再利用してみましょう。
"

/-- 演習5.2(1b)：Prop 上の同値を証明する。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  Hint "証明済みの定理に P、Q を渡すとゴールと一致します。。"
  Hint (hidden := true) "証明済みの定理に P、Q を渡すとゴールと一致します。`exact TextII.impAsOr {P} {Q}`。"
  exact TextII.impAsOr P Q

Conclusion "
Bool の等式の計算と Prop の同値の証明は別の操作です。この同値の順方向には一般に古典論理が必要です。第4問の逆方向の証明と比較してください。
"
