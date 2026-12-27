import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 8
Title "整数 −3 の二つの表現"

Introduction "
(0, 3) と (2, 5) では、どちらも引く分のほうが大きくなります。第7問と同じ方法で、負の整数も比べられますか。
"

/-- 整数 −3 の二つの表現。 -/
Statement : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  Hint "第5問を使い、二つの組が同値なら十分だと示します。"
  Hint (hidden := true) "入力例　`apply TextII.intMkEqOfRel`"
  apply TextII.intMkEqOfRel
  Hint "負の差を計算せず、交差和だけを表示します。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint "0 + 5 と 3 + 2 を比較します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.intExampleOne

Conclusion "
### 紙の証明
交差和は 0 + 5 = 3 + 2 です。したがって二組は同値で、どちらの類も −3 を表します。自然数で 0 − 3 を計算すると失われる情報を、組のまま保てました。

### 紙で考える課題
−3 と 2 を表す自然数の組をそれぞれ三つ以上挙げ、横軸を a、縦軸を b として格子点 (a, b) を描きましょう。同じ整数を表す点が傾き 1 の直線上に並ぶ理由を、交差和と整数の引き算の両方で説明してください。
"
