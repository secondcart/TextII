import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 32
Title "商型上の有理数：1/2+1/2"

Introduction "
分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

代表元の計算を同値関係に帰着します。
"

/-- 商型上の有理数：1/2+1/2。 -/
Statement : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  Hint (strict := true) "代表元の計算を同値関係に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint (strict := true) "交差積を明示します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (4 : ℤ) * 1 = 4 * 1`"
  change (4 : ℤ) * 1 = 4 * 1
  Hint (strict := true) "具体的な数が入った式を計算して、両辺を比べます。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.ratAdd
NewTheorem TextII.ratMulRespect

Conclusion "
### 証明を振り返る
通分の規則で 1/2 と 1/2 を足すと 4/4 です。1/1 との交差積は一致するので、商型ではどちらも同じ 1 を表します。
"
