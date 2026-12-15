import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 22
Title "演習26.3(3)-A：1/2と2/4の一致"

Introduction "ratSetoid は非零分母に制限した同値関係をまとめます。MyRat はその商型です。"

/-- 演習26.3(3)-A：1/2と2/4の一致。 -/
Statement : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  Hint "同値関係に帰着します。"
  apply Quotient.sound
  Hint "交差積を明示します。"
  change (1 : ℤ) * 4 = 2 * 2
  Hint "整数の計算です。"
  norm_num

NewDefinition TextII.MyRat TextII.frac TextII.ratSetoid TextII.mkRat
NewTheorem TextII.ratRelTrans

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
