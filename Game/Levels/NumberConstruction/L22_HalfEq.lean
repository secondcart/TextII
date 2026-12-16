import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 22
Title "1/2と2/4の一致"

Introduction "
分母は 0 でないという証明を持たせます。`rw [TextII.ratRel_iff]` で分数の同値性を交差積の等式に直し、非零条件をどこで使うかに注目しましょう。

ratSetoid は非零分母に制限した同値関係をまとめます。MyRat はその商型です。
"

/-- 1/2と2/4の一致。 -/
Statement : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  Hint (strict := true) "同値関係に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint (strict := true) "交差積を明示します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (1 : ℤ) * 4 = 2 * 2`"
  change (1 : ℤ) * 4 = 2 * 2
  Hint (strict := true) "整数の計算です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.MyRat TextII.frac TextII.ratSetoid TextII.mkRat
NewTheorem TextII.ratRelTrans

Conclusion "
### 紙の証明
分母 2 と 4 はどちらも 0 ではない。分数の同値条件は、分子と相手の分母を掛けた二つの積が等しいことである。1×4 = 2×2 なので商型では二つの分数が一致する。
"
