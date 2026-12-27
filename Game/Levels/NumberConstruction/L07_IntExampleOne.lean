import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 7
Title "整数 2 の二つの表現"

Introduction "
第1問で比べた二つの組を、今度は `TextII.mkInt` で整数に移します。第1問の計算結果をどこで使えますか。
"

/-- 整数 2 の二つの表現。 -/
Statement : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  Hint "第5問の定理を使い、類の等号から組についての目標に戻りましょう。"
  Hint (hidden := true) "入力例　`apply TextII.intMkEqOfRel`"
  apply TextII.intMkEqOfRel
  Hint "今の二組を引数に持つ第1問の定理を探します。"
  Hint (hidden := true) "入力例　`exact TextII.intPairExample`"
  exact TextII.intPairExample

NewTheorem TextII.intRelOfMkEq

Conclusion "
### 紙の証明
第1問で (3, 1) と (5, 3) の交差和が等しいことを確かめました。第5問より同値な代表元の類は等しいので、両方が同じ整数 2 を表します。
"
